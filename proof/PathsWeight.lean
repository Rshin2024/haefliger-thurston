import PathsLaunchSlots
import ChainRates

/-!
# A slower proper weight for the position complex

Keep the prescribed geometric compression levels unchanged. For
counting and incidence, use the geometric mean of the expenses and
the chosen compression level. A one-sided discounted supremum makes
that intermediate scale monotone with controlled adjacent ratios.
-/

noncomputable section
namespace HaefligerThurston.Paths.Weight
open Assembly.Rates Fourier Fourier.Tower Real Filter
open scoped Topology Classical

variable {J : Type} {p : Bootstrap.Parameters} {f : Tower.Family J p}
  (L : Tower.Levels f) (h : 4<p.κ)

def base (f : Tower.Family J p) (q : Row J) := expense f q+1

def start (q : Row J) := mid (base f) L.weight.val q

def factor (p : Bootstrap.Parameters) := 4*p.κ

def term (q : Row J) (j : ℕ) := start L (q.1,j)/factor p^(j-q.2)

def val (q : Row J) := ⨆ j, term L q j

lemma base_one (f : Tower.Family J p) (q : Row J) : 1 ≤ base f q :=
  le_add_of_nonneg_left (expense_nn _ _)

lemma start_one (q : Row J) : 1 ≤ start L q :=
  (base_one f q).trans (mid_ge _ _ _)

lemma base_dom : Dominates L.weight.val (base f) := by
  intro M hM
  filter_upwards [L.dominates (2*M) (by positivity),
    L.proper.diverge.eventually (eventually_ge_atTop (2*M))] with q he hq
  change 2*M*expense f q ≤ L.weight.val q at he
  change 2*M ≤ L.weight.val q at hq
  unfold base;linarith

lemma start_dom : Dominates L.weight.val (start L) :=
  (midway (base_dom L) (fun _ => zero_le_one.trans (base_one _ _))
    (fun q => (L.positive q).le)).2

lemma affine {M : ℝ} (hM : 0<M) :
    ∃ C : ℝ, 0≤C ∧ ∀ q, M*start L q ≤ C+L.weight.val q := by
  obtain ⟨C,hC⟩ := ((eventually_cofinite.mp (start_dom L M hM)).image
    (fun q => M*start L q)).exists_le
  refine ⟨max 0 C,le_max_left _ _,fun q => ?_⟩
  by_cases e : M*start L q ≤ L.weight.val q
  · exact e.trans (le_add_of_nonneg_left (le_max_left _ _))
  exact ((hC _ ⟨q,e,rfl⟩).trans (le_max_right _ _)).trans
    (le_add_of_nonneg_right (L.positive q).le)

include h

lemma factor_one : 1 ≤ factor p := by unfold factor;linarith
lemma factor_pos : 0 < factor p := zero_lt_one.trans_le (factor_one h)

lemma later (q : Row J) (d : ℕ) :
    L.weight.val (q.1,q.2+d) ≤ factor p^d * L.weight.val q := by
  induction d with
  | zero => rw [pow_zero,one_mul];exact le_rfl
  | succ d ih =>
    rw [pow_succ',mul_assoc]
    exact (L.upper (q.1,q.2+d)).trans (mul_le_mul_of_nonneg_left ih (factor_pos h).le)

lemma compare (q : Row J) (j : ℕ) :
    L.weight.val (q.1,j) ≤ factor p^(j-q.2)*L.weight.val q :=
  (L.monotone h q.1 (show j ≤ q.2+(j-q.2) by omega)).trans (later L h _ _)

lemma term_affine {M C : ℝ} (hc : 0≤C)
    (e : ∀ q, M*start L q ≤ C+L.weight.val q) (q : Row J) (j : ℕ) :
    M*term L q j ≤ C+L.weight.val q := by
  rw [term,← mul_div_assoc,div_le_iff₀ (pow_pos (factor_pos h) _),add_mul]
  exact (e _).trans (add_le_add (le_mul_of_one_le_right hc (one_le_pow₀ (factor_one h)))
    ((compare L h q j).trans_eq (mul_comm _ _)))

lemma bounded (q : Row J) : BddAbove (Set.range (term L q)) := by
  obtain ⟨C,c,v⟩ := affine L zero_lt_one
  exact ⟨C+L.weight.val q,by rintro _ ⟨j,rfl⟩;simpa only [one_mul] using term_affine L h c v q j⟩

lemma below (q : Row J) (j : ℕ) : term L q j ≤ val L q := le_ciSup (bounded L h q) j

lemma major (q : Row J) : start L q ≤ val L q := by
  simpa only [term,Nat.sub_self,pow_zero,div_one] using below L h q q.2

lemma one (q : Row J) : 1≤val L q := (start_one _ _).trans (major L h q)

lemma monotone (j : J) : Monotone (fun i => val L (j,i)) := by
  intro x y e
  apply ciSup_le
  intro m
  refine le_trans ?_ (below L h (j,y) m)
  unfold term
  exact div_le_div_of_nonneg_left (zero_le_one.trans (start_one L _)) (pow_pos (factor_pos h) _)
    (pow_le_pow_right₀ (factor_one h) (Nat.sub_le_sub_left e _))

lemma adjacent (q : Row J) : val L (Tower.succ q) ≤ factor p * val L q := by
  apply ciSup_le
  intro j
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (below L h q j) (factor_pos h).le)
  let c := factor p
  have u := factor_pos h
  change start L (q.1,j) / c^(j-(q.2+1)) ≤ c * (start L (q.1,j)/c^(j-q.2))
  calc
    _ = c * (start L (q.1,j)/c^(j-(q.2+1)+1)) := by
      rw [pow_succ];have v : 0<c := u;field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (zero_le_one.trans (start_one L _)) (pow_pos u _)
        (pow_le_pow_right₀ (factor_one h) (by omega))) u.le

lemma dominates : Dominates L.weight.val (val L) := by
  intro M hM
  obtain ⟨C,c,v⟩ := affine L (by positivity : 0<2*M)
  filter_upwards [L.proper.diverge.eventually (eventually_ge_atTop C)] with q hq
  change C ≤ L.weight.val q at hq
  have g : val L q ≤ (C+L.weight.val q)/(2*M) :=
    ciSup_le fun j => (le_div_iff₀' (by positivity)).mpr (term_affine L h c v q j)
  linarith [(le_div_iff₀ (by positivity : 0<2*M)).mp g]

lemma square (q : Row J) : L.weight.val q ≤ val L q ^ 2 := by
  have a : 0 ≤ L.weight.val q := (L.positive q).le
  have u := base_one f q
  have b : √(base f q * L.weight.val q) ≤ val L q := (le_max_right _ _).trans (major L h _)
  exact (le_mul_of_one_le_left a u).trans (Real.sqrt_le_iff.mp b).2

lemma proper : Assembly.Rates.Proper (val L) := by
  intro t
  apply (L.proper (t^2)).subset
  intro q e
  exact (square L h q).trans (pow_le_pow_left₀ (zero_le_one.trans (one L h _)) e _)

def weight (L : Tower.Levels f) (h : 4<p.κ) : ThinArray.Weight (Row J) :=
  ⟨val L,fun q => zero_lt_one.trans_le (one L h q),proper L h⟩

def witness (L : Tower.Levels f) (h : 4<p.κ) : ThinArray.Witness (weight L h) :=
  ⟨L.weight.val,fun q => (L.positive q).le,dominates L h⟩

end HaefligerThurston.Paths.Weight
