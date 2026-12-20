import FiniteCritical.OverlapReach
import FiniteCritical.OverlapSeries
import FiniteCritical.PackInverse
import FiniteCritical.ControlBounds

/-! # Actual partial maps and increments
For each assignment the rows define partial displacements, which are
realized by genuine C^r permutations. The endpoint identities and
inverse derivative bounds hold for the same maps.
-/

noncomputable section
namespace Critical.Overlap
open Set Metric Equiv FiniteOrderTools.Rapid
open scoped NNReal ContDiff

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {I : Type*} {N r M : ℕ} {K θ A C ε : ℝ}
variable {g : Fin N → Perm X} {Q : Fin (N+1) → Perm X}
variable {E O : Set X} {P : Grid I O r M K} {p : I → Fin N → ℝ} {h : X → X}

def through (p : I → Fin N → ℝ) (j : Fin (N+1)) (q : I) :=
  ∑ i : Fin N, if i.val < j.val then p q i else 0

lemma through_zero (p : I → Fin N → ℝ) : through p 0 = fun _ => 0 := by
  funext q
  simp [through]

lemma through_succ (p : I → Fin N → ℝ) (i : Fin N) :
    through p i.succ = fun q => through p i.castSucc q + p q i := by
  funext q
  have he (j : Fin N) :
      (if j.val < i.succ.val then p q j else 0) =
      (if j.val < i.castSucc.val then p q j else 0) + (if j = i then p q j else 0) := by
    by_cases hji : j = i
    · subst j; simp
    have ht : j.val < i.succ.val ↔ j.val < i.castSucc.val := by
      simp only [Fin.val_succ, Fin.val_castSucc]
      omega
    simp only [ht,ite_eq_right hji,add_zero]
  unfold through
  simp only [he, Finset.sum_add_distrib, Finset.sum_ite_eq',Finset.mem_univ,ite_true]

lemma Weights.through_last (w : Weights P g p θ) : through p (Fin.last N) = fun _ => 1 := by
  funext q
  simp only [through, Fin.val_last, Fin.isLt, ite_true, w.unity]

lemma Weights.through_bounds (w : Weights P g p θ) (j : Fin (N+1)) (q : I) :
    0 ≤ through p j q ∧ through p j q ≤ 1 := by
  constructor
  · exact Finset.sum_nonneg fun i _ => by split; exact w.nonneg q i; exact le_rfl
  · rw [← w.unity q]
    exact Finset.sum_le_sum fun i _ => by split; exact le_rfl; exact w.nonneg q i

lemma Weights.bounds (w : Weights P g p θ) (i : Fin N) (q : I) :
    0 ≤ p q i ∧ p q i ≤ 1 := by
  exact ⟨w.nonneg _ _, (Finset.single_le_sum (fun j _ => w.nonneg q j)
    (Finset.mem_univ i)).trans (w.unity q).le⟩

/-- Lipschitz bound for a map whose displacement has size at most one. -/
lemma lip_two {f : X → X} (hr : 1 ≤ r) (hf : ContDiff ℝ r f) (hb : Size (f-id) r 1)
    (x y : X) : dist (f x) (f y) ≤ 2 * dist x y := by
  have hd := hf.differentiable (by exact_mod_cast (show r ≠ 0 by omega))
  let c : ℝ≥0 := ⟨2, by norm_num⟩
  have hp (z : X) : ‖fderiv ℝ f z‖₊ ≤ c := by
    change ‖fderiv ℝ f z‖ ≤ 2
    rw [← norm_iteratedFDeriv_one]
    exact (Calculus.positive_jet hf (hb z) 1 le_rfl hr).trans (by norm_num)
  exact (lipschitzWith_of_nnnorm_fderiv_le hd hp).dist_le_mul x y

/-- The permutations Q, indexed by the number of applied weights. -/
structure Rows (P : Grid I O r M K) (p : I → Fin N → ℝ) (h : X → X)
    (Q : Fin (N+1) → Perm X) : Prop where
  disp : ∀ j, (Q j : X → X) - id = P.field h (through p j)
  regular : ∀ j, ContDiff ℝ r (Q j : X → X)
  back : ∀ j, ContDiff ℝ r ((Q j).symm : X → X)
  unit : ∀ j, Size (((Q j).symm : X → X) - id) r 1

theorem rows_exist [CompleteSpace X] [Nontrivial X] (w : Weights P g p θ)
    (hr : 1 ≤ r) (he : E ⊆ O) (ho : Oᶜ.Nonempty) (hh : Flat E h r A)
    (hs : 2 * Calculus.cost r * (jetCost r K * A * M) ≤ 1) :
    ∃ Q, Rows P p h Q := by
  let a := jetCost r K * A * M
  have ha : 0 ≤ a := mul_nonneg (mul_nonneg
    (jetCost_pos r (zero_lt_one.trans_le P.constant)).le hh.nonneg) (Nat.cast_nonneg _)
  have hlt : a < 1 := by
    change 2 * Calculus.cost r * a ≤ 1 at hs
    linarith only [hs, mul_le_mul_of_nonneg_right (Calculus.cost_ge r) ha]
  have b (j : Fin (N+1)) := P.field_size he ho hh (w.through_bounds j)
  choose Q hQ hreg hback using fun j => Pack.small_perm hr
    (P.field_regular he ho hh (w.through_bounds j)) (b j) hlt
  refine ⟨Q, hQ, hreg, hback, fun j => ?_⟩
  have hbj : Size (Pack.disp (Q j)) r a := by rw [hQ]; exact b _
  exact Calculus.size_mono (Pack.inv_bound hr (hreg j) hbj hs) le_rfl hs

lemma Rows.start (z : Rows P p h Q) : Q 0 = 1 := by
  have h0 := z.disp 0
  rw [through_zero,P.field_zero,sub_eq_zero] at h0
  exact Perm.ext fun x => congrFun h0 x

lemma Rows.finish (z : Rows P p h Q) (w : Weights P g p θ)
    (he : E ⊆ O) (hh : Flat E h r A) {H : Perm X} (hH : (H : X → X) - id = h) :
    Q (Fin.last N) = H := by
  have hl := z.disp (Fin.last N)
  rw [w.through_last, P.field_one he hh, ← hH] at hl
  exact Perm.ext fun x => congrFun (sub_left_inj.mp hl) x

lemma Rows.increment (z : Rows P p h Q) (i : Fin N) :
    (Q i.succ : X → X) - (Q i.castSucc : X → X) = P.field h (fun q => p q i) := by
  have hs := z.disp i.succ
  rw [through_succ,P.field_add,← z.disp] at hs
  have he := sub_eq_of_eq_add' hs
  simpa only [sub_sub_sub_cancel_right] using he

lemma Rows.fragment_eq (z : Rows P p h Q) (i : Fin N) :
    (fragment Q i : X → X) - id =
      P.field h (fun q => p q i) ∘ (Q i.castSucc).symm := by
  rw [← z.increment i]
  funext x
  simp only [Function.comp_apply, Pi.sub_apply, fragment, Equiv.trans_apply,
    Equiv.apply_symm_apply,id_eq]

theorem Rows.control (z : Rows P p h Q) (w : Weights P g p θ) (hr : 1 ≤ r)
    (hh : Flat E h r (C * ε)) (hc : 0 ≤ C) (hε : 0 ≤ ε) (hg : BiLip g 2) :
    Control g Q E r 2 C ε := by
  refine ⟨hr,hg,hc,hε,fun j => lip_two hr (z.back j) (z.unit j),?_,?_⟩
  · intro j y
    rw [dist_eq_norm]
    change ‖(((Q j : X → X) - id) : X → X) y‖ ≤ _
    rw [z.disp]
    exact P.field_depth hh (w.through_bounds j) y
  · intro i y
    rw [dist_eq_norm]
    change ‖((Q i.succ : X → X) - (Q i.castSucc : X → X)) y‖ ≤ _
    rw [z.increment]
    exact P.field_depth hh (w.bounds i) y

end Critical.Overlap
