import Gap.STangent
import Gap.SHaarBase

/-! # A pointwise majorant and its integral for the tangent approximation -/

noncomputable section
namespace Gap.S
open MeasureTheory

variable {N X R r x : ℝ} {A : Mat ℝ}

private theorem error_majorant (h : Params N X R) (hd : A.det = 1) (hb : A.Bound X)
    (hr : Root A N R r) (hx : |x-r| ≤ R) (u : ℝ) :
    ‖ker N A x u - lin N A r x u‖ ≤
      160*X^3*R * Real.sqrt N * |haar N u x| +
      8*X * Real.sqrt N * |haar N u (A.mob x) - haar N u (tangent A r x)| := by
  have hX : 0 < X := zero_lt_one.trans_le h.x
  have hN : 0 < N := zero_lt_one.trans_le h.n
  have hR := h.r
  rw [Real.norm_eq_abs, ker, lin]
  by_cases hz : haar N u x = 0
  · simp only [hz, mul_zero, sub_zero, abs_zero, zero_add]
    positivity
  have he := amplitude_diff h hd hb hr hx (haar_support hN hz)
  have hc : |cut r| ≤ 1 := by
    unfold cut
    rw [abs_of_nonneg (le_max_left ..)]
    exact max_le zero_le_one (min_le_left ..)
  have ha : |cut r * |A.den r|⁻¹| ≤ 8*X := by
    rw [abs_mul, abs_of_nonneg (show 0 ≤ |A.den r|⁻¹ by positivity)]
    exact (mul_le_of_le_one_left (by positivity) hc).trans (tangent_bounds h hd hb hr hx).1
  calc
    _ = |(cut u * |A.den x|⁻¹ - cut r * |A.den r|⁻¹) *
        haar N u (A.mob x) * haar N u x +
        (cut r * |A.den r|⁻¹) * haar N u x *
          (haar N u (A.mob x) - haar N u (tangent A r x))| := by
      congr 1
      ring
    _ ≤ _ := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul he (haar_bound _ _ _) (abs_nonneg _) (by positivity)) (abs_nonneg _)
      · rw [abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul ha (haar_bound _ _ _) (abs_nonneg _) (by positivity)) (abs_nonneg _)

theorem traceAt_diff_aux (h : Params N X R) (hd : A.det = 1) (hb : A.Bound X)
    (hr : Root A N R r) (hx : |x-r| ≤ R)
    (hk : Integrable (ker N A x)) (hl : Integrable (lin N A r x))
    (hs : (∫ u, |haar N u (A.mob x) - haar N u (tangent A r x)|) ≤
      4 * Real.sqrt N * |A.mob x - tangent A r x|) :
    |traceAt N A x - linAt N A r x| ≤ 160*X^3*R + 8704*X^5*N*R^2 := by
  have hX : 0 < X := zero_lt_one.trans_le h.x
  have hN : 0 < N := zero_lt_one.trans_le h.n
  have hR := h.r
  have h₁ := (haar_int hN x).abs.const_mul (160*X^3*R * Real.sqrt N)
  have h₂ := ((haar_int hN (A.mob x)).sub (haar_int hN (tangent A r x))).abs.const_mul
    (8*X * Real.sqrt N)
  rw [traceAt, linAt, ← integral_sub hk hl, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (h₁.add h₂)
    (Filter.Eventually.of_forall (error_majorant h hd hb hr hx))).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add h₁ h₂, integral_const_mul, integral_const_mul]
  have ht := (tangent_bounds h hd hb hr hx).2.2.2
  calc
    _ ≤ 160*X^3*R * Real.sqrt N * (Real.sqrt N / N) +
        8*X * Real.sqrt N * (4 * Real.sqrt N * (272*X^4*R^2)) := by
      exact add_le_add (mul_le_mul_of_nonneg_left (haar_abs_int hN x) (by positivity))
        (mul_le_mul_of_nonneg_left (hs.trans (mul_le_mul_of_nonneg_left ht
          (by positivity))) (by positivity))
    _ = 160*X^3*R * (Real.sqrt N * Real.sqrt N) / N +
        8704*X^5*(Real.sqrt N * Real.sqrt N)*R^2 := by ring
    _ = _ := by rw [Real.mul_self_sqrt hN.le, mul_div_cancel_right₀ _ hN.ne']

end Gap.S
