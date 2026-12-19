import FourierTame
/-!
# Linear growth in the highest input gauge for bounded-length products

The low bound is fixed and the word length is bounded in advance. The
result requires no high-order smallness of the raw or generated maps.
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tame
open Smooth Prefix AffinePlot.Sheets
open HaefligerThurston.Tame
open scoped Topology ContDiff

variable {ι : Type} [Fintype ι] {t a b A B : ℝ} {n m : ℕ} {g : Lifts ι}

lemma gauge_mono (g : Lifts ι) (e : m ≤ n) : torusGauge g m ≤ torusGauge g n :=
  torusGauge_le ((size g n).mono e le_rfl)

lemma common_scale (ι : Type) [Fintype ι] (n : ℕ) (ha : 0<A) (hb : 0≤B) :
    ∃ t a : ℝ, 0 < t ∧ t ≤ 1 ∧ 0 ≤ a ∧ a ≤ A ∧ a ≤ B*t^n ∧
    ∀ g : Lifts ι, torusGauge g 1 ≤ A → torusGauge g (n+1) ≤ B →
      Bound t n g (cost n*a) := by
  rcases le_total B A with h|h
  · refine ⟨1,B,zero_lt_one,le_rfl,hb,h,by simp,fun g _ hi => ?_⟩
    exact bound_at zero_lt_one ((gauge_mono g (by omega)).trans hi) (by simpa using hi)
  by_cases hn : n=0
  · subst n
    refine ⟨1,A,zero_lt_one,le_rfl,ha.le,le_rfl,by simpa using h,fun g lo _ => ?_⟩
    exact bound_at zero_lt_one lo (by simpa using lo)
  have hp := ha.trans_le h
  let t := (A/B)^((n:ℝ)⁻¹)
  have ht : 0<t := Real.rpow_pos_of_pos (by positivity) _
  have e : B*t^n = A := by
    rw [show t^n = A/B from Real.rpow_inv_natCast_pow (by positivity) hn,mul_div_cancel₀ _ hp.ne']
  have hu : t ≤ 1 := Real.rpow_le_one (by positivity) ((div_le_one hp).mpr h) (by positivity)
  exact ⟨t,A,ht,hu,ha.le,le_rfl,e.ge,fun g lo hi =>
    bound_at ht lo ((mul_le_mul_of_nonneg_right hi (pow_nonneg ht.le _)).trans_eq e)⟩

def fee (n : ℕ) (A : ℝ) : ℕ → ℝ
  | 0 => 0
  | m+1 => chain (n+1)*cost n*(fee n A m*A+1)^(n+1)+fee n A m

lemma fee_nn (ha : 0≤A) (n m : ℕ) : 0 ≤ fee n A m := by
  have h := chain_ge (n+1)
  have hc := cost_ge n
  induction m with
  | zero => rfl
  | succ m ih => rw [fee];positivity

lemma Bound.one (ι : Type) [Fintype ι] (t : ℝ) (n : ℕ) : Bound t n (1:Lifts ι) 0 := by
  have e : displacement (1:Lifts ι) = 0 := by rw [displacement,action_one,sub_self]
  constructor
  · intro x;rw [e,Pi.zero_apply,norm_zero]
  · intro i _ x
    rw [e,norm_iteratedFDeriv_fderiv,show (0:Space ι → Space ι) = (fun _ => 0) from rfl,
      iteratedFDeriv_fun_zero,Pi.zero_apply,norm_zero,mul_zero]

lemma Bound.mono (u : Bound t n g a) (h : a ≤ b) : Bound t n g b :=
  ⟨fun x => (u.value x).trans h,u.higher.mono le_rfl h⟩

lemma length_bound (ht : 0<t) (ha : 0≤a) (hA : a≤A)
    (l : List (Lifts ι)) (h : ∀ x ∈ l, Bound t n x (cost n*a)) (hm : l.length ≤ m) :
    Bound t n l.prod (fee n A m*a) := by
  have hA' := ha.trans hA
  induction m generalizing l with
  | zero =>
    have e := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hm)
    rw [e,List.prod_nil,fee,zero_mul];exact Bound.one _ _ _
  | succ m ih =>
    have hf := fee_nn hA' n m
    have hd := chain_ge (n+1)
    have hc := cost_ge n
    cases l with
    | nil =>
      rw [List.prod_nil]
      exact (Bound.one _ _ _).mono (mul_nonneg (fee_nn hA' n (m+1)) ha)
    | cons x l =>
      have h₁ := h x (List.mem_cons_self ..)
      have h₂ := ih l (fun y hy => h y (List.mem_cons_of_mem _ hy)) (Nat.le_of_succ_le_succ hm)
      rw [List.prod_cons,fee]
      apply (h₁.mul ht h₂).mono
      have he : (fee n A m*a+1)^(n+1) ≤ (fee n A m*A+1)^(n+1) :=
        pow_le_pow_left₀ (by positivity) (add_le_add_left (mul_le_mul_of_nonneg_left hA hf) _) _
      apply (add_le_add_left (mul_le_mul_of_nonneg_left he
        (by positivity : 0≤chain (n+1)*(cost n*a))) _).trans
      exact le_of_eq (by ring)

theorem word (ha : 0<A) (hb : 0≤B) (l : List (Lifts ι))
    (h : ∀ x ∈ l, torusGauge x 1 ≤ A ∧ torusGauge x (n+1) ≤ B)
    (hm : l.length ≤ m) : torusGauge l.prod (n+1) ≤ fee n A m*B := by
  obtain ⟨t,a,ht,hu,ha₀,hA,e,w⟩ := common_scale ι n ha hb
  have hh := length_bound ht ha₀ hA l (fun x hx => w x (h x hx).1 (h x hx).2) hm
  exact torusGauge_le (hh.unscale ht hu ((mul_le_mul_of_nonneg_left e (fee_nn ha.le n m)).trans_eq
    (mul_assoc _ _ _).symm))

end HaefligerThurston.Fourier.Tame
