import Gap.GBase
import FiniteCritical.SpectralL2

/-! # The square of an interval average is bounded by the average of the square. -/
noncomputable section
namespace Gap
open MeasureTheory Critical.Spectral
open scoped ENNReal

theorem mean_sq_le {N : ℝ} (hN : 0 < N) (x : H) (u : ℝ) :
    (mean N x u)^2 ≤ N * ∫ t in Set.Ico u (u+1/N), (x t)^2 := by
  have hs : MeasurableSet (Set.Ico u (u+1/N)) := measurableSet_Ico
  have hf : volume (Set.Ico u (u+1/N)) ≠ ∞ := measure_Ico_lt_top.ne
  have hu : u ≤ u+1/N := le_add_of_nonneg_right (by positivity)
  have h := pow_le_pow_left₀ (norm_nonneg _) (unitInd_test_le x hs hf) 2
  rw [mul_pow, unitInd_norm_sq hs hf, norm_cut_sq x hs, unitInd, L2.inner_indicatorConstLp_one,
    Real.norm_eq_abs, sq_abs, Real.volume_real_Ico_of_le hu, add_sub_cancel_left] at h
  rw [mean, mul_pow]
  refine (mul_le_mul_of_nonneg_left h (sq_nonneg N)).trans ?_
  rw [← mul_assoc, show N^2 * (1/N) = N by field_simp]

end Gap
