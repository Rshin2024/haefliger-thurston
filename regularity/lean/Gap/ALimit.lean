import Gap.ABase

/-! Removal of the final interval-average remainder in the two-power estimate. -/
noncomputable section
namespace Gap
open Filter
open scoped Topology InnerProductSpace

theorem A_limit {T : Op} {c : ℝ} (hc : 1 ≤ c) (a : ℕ) (x : H)
    (ht : Tendsto (fun b : ℕ => B ((2:ℝ)^b) x x) atTop (𝓝 (‖x‖^2)))
    (hf : ∀ b : ℕ, a ≤ b →
      ‖(c • T) x‖ ≤ 2 * ‖x‖ + c * Real.sqrt (B ((2:ℝ)^a) x x) +
        c * Real.sqrt (ARest b x x)) :
    ‖T x‖ ≤ 2 / c * ‖x‖ + Real.sqrt (B ((2:ℝ)^a) x x) := by
  have hr : Tendsto (fun b : ℕ => ARest b x x) atTop (𝓝 0) := by
    have hl := ht.const_sub (‖x‖^2)
    rw [show (‖x‖^2 : ℝ) - ‖x‖^2 = 0 from sub_self _] at hl
    simpa only [ARest, real_inner_self_eq_norm_sq] using hl
  let R := 2 * ‖x‖ + c * Real.sqrt (B ((2:ℝ)^a) x x)
  have hlim : Tendsto (fun b => R + c * Real.sqrt (ARest b x x)) atTop (𝓝 R) := by
    simpa only [Real.sqrt_zero, mul_zero, add_zero] using (hr.sqrt.const_mul c).const_add R
  have h : ‖(c • T) x‖ ≤ R :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hlim (eventually_ge_atTop a |>.mono hf)
  have hp : 0 < c := zero_lt_one.trans_le hc
  change ‖c • T x‖ ≤ R at h
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp] at h
  apply le_of_mul_le_mul_left _ hp
  rw [mul_add, ← mul_assoc c, mul_div_cancel₀ _ hp.ne']
  exact h

end Gap
