import AffinePlotRate

/-!
# Choosing the dyadic depth

A target rate A and a width budget W greater than 2pA give enough
room to cover any fixed input multiplicity and fixed Lipschitz bound.
The depth is independent of the latter constants.
-/

noncomputable section
namespace HaefligerThurston.AffinePlot.Stairs
open Real Filter

def depth (A T : ℝ) := ⌈2*A*T / Real.log 2⌉₊

lemma depth_bounds {A T : ℝ} (hA : 0 < A) (hT : 0 ≤ T) :
    2*A*T ≤ depth A T * log 2 ∧ depth A T * log 2 ≤ 2*A*T + log 2 := by
  have h : 0 < log 2 := log_pos (by norm_num)
  refine ⟨(div_le_iff₀ h).mp (Nat.le_ceil _),?_⟩
  exact (mul_le_mul_of_nonneg_right
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ 2*A*T / log 2)).le h.le).trans_eq
      (by rw [add_mul,div_mul_cancel₀ _ h.ne',one_mul])

lemma two_pow (k : ℕ) : (2:ℝ)^k = exp (k * log 2) := by
  rw [exp_nat_mul,exp_log (by norm_num : (0:ℝ)<2)]

lemma exp_eventually {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∀ᶠ T : ℝ in atTop, b ≤ exp (a*T) :=
  (tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop ha)).eventually (eventually_ge_atTop b)

lemma depth_count (p N : ℕ) {A W : ℝ} (hA : 0 < A) (hW : 2*p*A < W) :
    ∀ᶠ T : ℝ in atTop, ((N * 2^(p*depth A T) : ℕ) : ℝ) ≤ exp (W*T) := by
  filter_upwards [eventually_ge_atTop 0,
    exp_eventually (sub_pos.mpr hW) ((N:ℝ) * exp (p * log 2))] with T hT h
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,two_pow,Nat.cast_mul,mul_assoc]
  have e := mul_le_mul_of_nonneg_left (depth_bounds hA hT).2 (Nat.cast_nonneg (α:=ℝ) p)
  apply (mul_le_mul_of_nonneg_left (exp_le_exp.mpr e) (Nat.cast_nonneg (α:=ℝ) N)).trans
  rw [mul_add,exp_add,mul_comm (exp (_ * (2*A*T))),← mul_assoc]
  apply (mul_le_mul_of_nonneg_right h (exp_pos _).le).trans_eq
  rw [← exp_add]
  congr 1
  ring

lemma depth_size (p : ℕ) (C : ℝ) {A : ℝ} (hA : 0 < A) :
    ∀ᶠ T : ℝ in atTop, C * (p * (1/2:ℝ)^depth A T) ≤ exp (-A*T) := by
  filter_upwards [eventually_ge_atTop 0,exp_eventually hA (C*p)] with T hT h
  rw [one_div,inv_pow,← mul_assoc,two_pow,← div_eq_mul_inv]
  apply (div_le_iff₀ (exp_pos _)).mpr
  rw [← exp_add]
  exact h.trans (exp_le_exp.mpr (by linarith [(depth_bounds hA hT).1]))

lemma depth_small {A : ℝ} (hA : 0 < A) :
    ∀ᶠ T : ℝ in atTop, exp (-A*T) ≤ 1/4 := by
  filter_upwards [exp_eventually hA 4] with T h
  rw [neg_mul,exp_neg,one_div]
  simpa only [one_div] using one_div_le_one_div_of_le (by norm_num) h

end HaefligerThurston.AffinePlot.Stairs
