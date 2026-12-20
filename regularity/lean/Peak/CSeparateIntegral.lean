import Peak.Base
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Uniform decay on a common compact support controls the integral. -/

noncomputable section
namespace Peak
open MeasureTheory Filter Metric
open scoped Topology

theorem integral_zero_of_ball_bound {d : Shape} (F : ℕ → E d → ℝ) (R : ℝ) (η : ℕ → ℝ)
    (hη : Tendsto η atTop (𝓝 0)) (hb : ∀ᶠ m in atTop, ∀ x, |F m x| ≤ η m)
    (hoff : ∀ m x, x ∉ closedBall (0 : E d) R → F m x = 0) :
    Tendsto (fun m => ∫ x, F m x) atTop (𝓝 0) := by
  let B := closedBall (0 : E d) R
  have ht : Tendsto (fun m => η m * volume.real B) atTop (𝓝 0) := by
    simpa only [zero_mul] using hη.mul_const (volume.real B)
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [hb] with m hm
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (hoff m)]
  apply norm_setIntegral_le_of_norm_le_const (isCompact_closedBall _ _).measure_lt_top
  intro x _
  rw [Real.norm_eq_abs]
  exact hm x

end Peak
