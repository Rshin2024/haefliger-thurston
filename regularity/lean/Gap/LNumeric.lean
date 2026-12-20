import Gap.LData
import Mathlib.Tactic.Linarith

/-! Quantitative passage from the Hilbert norm bound to the sampled square
bound. The same quadrature accuracy controls the mass of the sampled part. -/

namespace Gap.Local

theorem numeric {e c X Y b s : ℝ} (he : 0 < e) (hc : 1 ≤ c) (hce : 6/c ≤ e)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hb : 0 ≤ b) (hb' : b ≤ X^2)
    (hy : Y ≤ 2/c*X + Real.sqrt b)
    (ha : |b-s| ≤ min (1/4) (e^2/4) * X^2) :
    Y^2 ≤ e^2*X^2 + 3/2*s ∧ 3/2*s ≤ 2*X^2 := by
  have hc0 : 0 < c := zero_lt_one.trans_le hc
  have hsmall : b - s ≤ e^2/4 * X^2 :=
    (abs_le.mp ha).2.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
  have hmass : |b - s| ≤ 1/4 * X^2 :=
    ha.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
  have hscale : 3 * (2/c * X) ≤ e * X := by
    rw [← mul_assoc, ← mul_div_assoc]
    norm_num
    exact mul_le_mul_of_nonneg_right hce hX
  have hsq := (sq_le_sq₀ (by positivity : 0 ≤ 3 * (2/c * X)) (mul_nonneg he.le hX)).mpr hscale
  have hcauchy : (2/c*X + Real.sqrt b)^2 ≤ 3*(2/c*X)^2 + 3/2*b := by
    nlinarith only [sq_nonneg (2*(2/c*X) - Real.sqrt b), Real.sq_sqrt hb]
  constructor
  · apply (pow_le_pow_left₀ hY hy 2).trans
    apply hcauchy.trans
    nlinarith only [hsq,hsmall]
  · linarith only [(abs_le.mp hmass).1,hb',sq_nonneg X]

end Gap.Local

