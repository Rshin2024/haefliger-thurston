import Peak.CDetBounds

/-! A uniform Lipschitz estimate for every actor with a fixed control bound. -/

noncomputable section
namespace Peak.Layer
open Metric

theorem jac_lip (d : Shape) (C : ℝ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {f : D d}, ctrl C f → ∀ x y,
      |jac f x - jac f y| ≤ K * dist x y := by
  let := FiniteDimensional.proper ℝ (Matrix d)
  have hd := Critical.Calculus.det_smooth (E d)
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : Matrix d) (C+1)).exists_bound_of_continuousOn
    (hd.continuous_fderiv (by simp)).continuousOn
  refine ⟨max 1 (max 0 B * C),le_max_left ..,?_⟩
  intro f hf x y
  have hm (z : E d) : fderiv ℝ (f : E d → E d) z ∈ closedBall (0 : Matrix d) (C+1) := by
    simpa only [mem_closedBall,dist_zero_right] using hf.fderiv_bound z
  have h := (convex_closedBall (0 : Matrix d) (C+1)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hd.differentiable (by simp) z) hB (hm y) (hm x)
  rw [Real.norm_eq_abs] at h
  refine h.trans ((mul_le_mul (le_max_right 0 B) (hf.fderiv_lip x y)
    (norm_nonneg _) (le_max_left ..)).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right ..) dist_nonneg

end Peak.Layer
