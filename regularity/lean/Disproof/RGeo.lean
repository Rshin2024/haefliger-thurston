import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace HTNegative

/-- The telescoping identity without division also covers the zero phase step. -/
theorem r_cos_avg_bound (m : ℕ) (a b : ℝ) (hb : |b| ≤ 1) :
    |(∑ j : Fin m, Real.cos (a + (j.val : ℝ) * b))| * |b| ≤ 8 := by
  have hhalf : |b / 2| ≤ Real.pi / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [Real.two_le_pi]
  have hpi : (1 : ℝ) / 2 ≤ 2 / Real.pi := by
    rw [le_div_iff₀ Real.pi_pos]
    linarith [Real.pi_le_four]
  have hstep : |b| ≤ 4 * |Real.sin (b / 2)| := by
    have h := (mul_le_mul_of_nonneg_right hpi (abs_nonneg (b / 2))).trans
      (Real.mul_abs_le_abs_sin hhalf)
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
    linarith
  let z := ∑ j ∈ Finset.range m, Real.cos (b * (j : ℝ) + a)
  have hsum : (∑ j : Fin m, Real.cos (a + (j.val : ℝ) * b)) = z := by
    unfold z
    rw [← Fin.sum_univ_eq_sum_range (fun j => Real.cos (b * (j : ℝ) + a)) m]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact congrArg Real.cos (by ring)
  have htel : |Real.sin (b / 2)| * |z| ≤ 1 := by
    unfold z
    rw [← abs_mul, Real.sin_mul_sum_cos, abs_mul]
    exact mul_le_one₀ (Real.abs_sin_le_one _) (abs_nonneg _) (Real.abs_cos_le_one _)
  rw [hsum, mul_comm]
  have h := mul_le_mul_of_nonneg_right hstep (abs_nonneg z)
  rw [mul_assoc] at h
  linarith

end HTNegative
