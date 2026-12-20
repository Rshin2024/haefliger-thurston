import Gap.GInterval
import Gap.GFubini
import Gap.GWindow

/-! # The uncut interval average defines a positive bounded bilinear form -/
noncomputable section
namespace Gap
open MeasureTheory
open scoped InnerProductSpace

theorem mean_sq_integrable (N : ℝ) (x : H) :
    Integrable (fun u => (mean N x u)^2) := by
  by_cases hN : 0 < N
  · apply (window_energy hN x).1.mono' ((mean_continuous N x).pow 2).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun u => by
      rw [Pi.pow_apply,Real.norm_of_nonneg (sq_nonneg _)]
      exact mean_sq_le hN x u
  have he (u : ℝ) : Set.Ico u (u+1/N) = ∅ :=
    Set.Ico_eq_empty_of_le (add_le_of_nonpos_right
      (div_nonpos_of_nonneg_of_nonpos zero_le_one (not_lt.mp hN)))
  simp_rw [mean,he]
  simp

theorem mean_integrable (N : ℝ) (x y : H) :
    Integrable (fun u => mean N x u * mean N y u) := by
  apply ((mean_sq_integrable N x).add (mean_sq_integrable N y)).mono'
    ((mean_continuous N x).mul (mean_continuous N y)).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro u
  rw [Pi.mul_apply,Pi.add_apply,Real.norm_eq_abs]
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (mean N x u + mean N y u)],
    by nlinarith [sq_nonneg (mean N x u - mean N y u)]⟩

theorem B_le {N : ℝ} (hN : 0 < N) (x : H) : B N x x ≤ ‖x‖^2 := by
  obtain ⟨hi,he⟩ := window_energy hN x
  rw [B,← he]
  simp_rw [← sq]
  exact integral_mono (mean_sq_integrable N x) hi (mean_sq_le hN x)

theorem B_nonneg {N : ℝ} (_hN : 0 < N) (x : H) : 0 ≤ B N x x :=
  integral_nonneg fun _ => mul_self_nonneg _

theorem B_comm (N : ℝ) (x y : H) : B N x y = B N y x := by
  unfold B
  simp_rw [mul_comm (mean N x _) (mean N y _)]

theorem B_add_left (N : ℝ) (x y z : H) : B N (x+y) z = B N x z + B N y z := by
  have hadd (u : ℝ) : mean N (x+y) u = mean N x u + mean N y u := by
    simp only [mean_inner,inner_add_left]
  simp_rw [B,hadd,add_mul]
  exact integral_add (mean_integrable N x z) (mean_integrable N y z)

theorem B_smul_left (N a : ℝ) (x y : H) : B N (a • x) y = a * B N x y := by
  have he (u : ℝ) : mean N (a • x) u = a * mean N x u := by
    simp only [mean_inner,real_inner_smul_left]
  simp_rw [B,he,mul_assoc]
  exact integral_const_mul _ _

end Gap
