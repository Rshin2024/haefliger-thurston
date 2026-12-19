import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform contraction in all derivative orders

The exponent from the affine expansion is exact. Only the additive
remainder receives a threshold depending on the derivative order.
-/

noncomputable section
namespace HaefligerThurston.Factor
open Real

/-- Coefficient supplied by the transported L² inequality. A single
constant controls the inflated weights, Jacobian and derivative. -/
def expansion (n r : ℕ) (C δ : ℝ) :=
  (1+δ) * ((1+C*δ^2)/(1+δ))^r *
    √((1+C*δ) * ((1+δ)^n * (1+C*δ^2)) * (1+C*δ^2))

def leading (n r : ℕ) (C δ : ℝ) :=
  (1+δ) ^ (1 - (r:ℝ) + (n:ℝ)/2) * (1+C*δ) * exp (2*C*r*δ^2)

lemma expansion_nonneg (n r : ℕ) {C δ : ℝ} (hc : 0 ≤ C) (hd : 0 ≤ δ) :
    0 ≤ expansion n r C δ := by unfold expansion; positivity

lemma leading_nonneg (n r : ℕ) {C δ : ℝ} (hc : 0 ≤ C) (hd : 0 ≤ δ) :
    0 ≤ leading n r C δ := by unfold leading; positivity

lemma scale_identity (n r : ℕ) {a b u : ℝ} (hu : 0 < u) :
    u * (b/u)^r * (a * √(u^n) * b) * b^2 =
      u ^ (1 - (r:ℝ) + (n:ℝ)/2) * a * b^(r+3) := by
  have he : u ^ ((n:ℝ)/2) = √(u^n) := by
    rw [div_eq_mul_one_div, rpow_mul hu.le, rpow_natCast, sqrt_eq_rpow]
  rw [rpow_add hu, rpow_sub hu, he, rpow_one, rpow_natCast, div_pow,
    pow_add b r 3]
  ring

lemma extra_powers (r : ℕ) (hr : 3 ≤ r) {C δ : ℝ} (hc : 0 ≤ C) :
    (1+C*δ^2)^(r+3) ≤ exp (2*C*r*δ^2) := by
  have he : 1+C*δ^2 ≤ exp (C*δ^2) := by linarith [add_one_le_exp (C*δ^2)]
  apply (pow_le_pow_left₀ (by positivity) he (r+3)).trans
  rw [← exp_nat_mul, exp_le_exp]
  push_cast
  have hr' : (3:ℝ) ≤ r := by exact_mod_cast hr
  linarith [mul_le_mul_of_nonneg_right hr' (show 0 ≤ C*δ^2 by positivity)]

/-- Both outer near-identity factors can be kept in the leading bound.
They are the derivative of Y and the inverse matrix of the residual. -/
theorem expansion_le (n r : ℕ) (hr : 3 ≤ r) {C δ : ℝ} (hc : 0 ≤ C) (hd : 0 ≤ δ) :
    (1+C*δ^2) * expansion n r C δ * (1+C*δ^2) ≤ leading n r C δ := by
  let a := 1+C*δ
  let b := 1+C*δ^2
  let u := 1+δ
  have ha : 1 ≤ a := by unfold a; exact le_add_of_nonneg_right (by positivity)
  have ha₀ : 0 ≤ a := zero_le_one.trans ha
  have hb : 0 ≤ b := by unfold b; positivity
  have hu : 0 < u := by unfold u; positivity
  have hs : √(a * (u^n * b) * b) ≤ a * √(u^n) * b := by
    apply sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, mul_pow, sq_sqrt (by positivity)]
    have hsq : a ≤ a^2 := by nlinarith
    calc
      _ = a * u^n * b^2 := by ring
      _ ≤ _ := by gcongr
  calc
    _ = u * (b/u)^r * √(a * (u^n * b) * b) * b^2 := by
      change b * (u * (b/u)^r * √(a * (u^n * b) * b)) * b = _
      ring
    _ ≤ u * (b/u)^r * (a * √(u^n) * b) * b^2 := by gcongr
    _ = _ := scale_identity n r hu
    _ ≤ leading n r C δ := mul_le_mul_of_nonneg_left (extra_powers r hr hc)
      (show 0 ≤ u ^ (1 - (r:ℝ) + (n:ℝ)/2) * a by positivity)

lemma log_growth {δ : ℝ} (hd : 0 ≤ δ) (hd' : δ ≤ 1) :
    δ/2 ≤ log (1+δ) := by
  apply le_trans _ (one_sub_inv_le_log_of_pos (by positivity : 0 < 1+δ))
  have hs : (1+δ)⁻¹ ≤ 1-δ/2 := by
    rw [inv_le_iff_one_le_mul₀ (by positivity : 0 < 1+δ)]
    nlinarith
  linarith

lemma negative_exp {δ : ℝ} (hd : 0 ≤ δ) (hd' : δ ≤ 1/6) :
    exp (-(6*δ)) ≤ 1-3*δ := by
  rw [exp_neg]
  apply (one_div_le_one_div_of_le (by positivity : 0 < 6*δ+1)
    (add_one_le_exp (6*δ)) |>.trans ?_ |>.trans' (le_of_eq (one_div _).symm))
  rw [div_le_iff₀ (by positivity : 0 < 6*δ+1)]
  nlinarith

/-- One order threshold and one smallness condition suffice for *all*
larger orders. No r-dependent constant is used in choosing this threshold. -/
theorem leading_gap {n r : ℕ} {C δ : ℝ} (hc : 0 ≤ C)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1/6) (hsmall : 8*C*δ ≤ 1)
    (hr : 4*(C + (1+(n:ℝ)/2)/2 + 6) ≤ (r:ℝ)) :
    leading n r C δ ≤ 1-3*δ := by
  have hp : 0 < 1+δ := by positivity
  have hn : 0 ≤ (n:ℝ) := by positivity
  have hlog := log_growth hd (by linarith)
  have hpow : 1 - (r:ℝ) + (n:ℝ)/2 ≤ 0 := by linarith
  have he : 1+C*δ ≤ exp (C*δ) := by linarith [add_one_le_exp (C*δ)]
  unfold leading
  rw [rpow_def_of_pos hp]
  apply le_trans _ (negative_exp hd hd')
  calc
    _ ≤ exp (log (1+δ) * (1-(r:ℝ)+(n:ℝ)/2)) * exp (C*δ) *
        exp (2*C*r*δ^2) := by gcongr
    _ ≤ _ := by
      rw [← exp_add, ← exp_add, exp_le_exp]
      linarith only [mul_le_mul_of_nonpos_right hlog hpow,
        mul_le_mul_of_nonneg_right hsmall (show 0 ≤ (r:ℝ)*δ by positivity),
        mul_le_mul_of_nonneg_right hr hd]

lemma threshold_exists (n s₀ : ℕ) (C : ℝ) :
    ∃ s : ℕ, s₀ ≤ s ∧ 3 ≤ s ∧
      ∀ r : ℕ, s ≤ r → 4*(C + (1+(n:ℝ)/2)/2 + 6) ≤ (r:ℝ) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (4*(C + (1+(n:ℝ)/2)/2 + 6))
  refine ⟨k+s₀+3, by omega, by omega, ?_⟩
  intro r hr
  exact hk.le.trans (by exact_mod_cast (show k ≤ r by omega))

lemma quantitative_gap {L C δ : ℝ} (hd : 0 ≤ δ) (hl : L ≤ 1-3*δ)
    (hsmall : C*δ ≤ 1) : L + C*δ^2 ≤ 1-2*δ := by
  linarith [mul_le_mul_of_nonneg_right hsmall hd]

end HaefligerThurston.Factor
