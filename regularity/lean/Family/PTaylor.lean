import Family.PBasis

/-! Uniform first-order control for the probe net in dimension 2d. -/
noncomputable section
namespace HTFamily.P

open Metric Set
open scoped ContDiff

/-- The derivative of a controlled probe is Lipschitz with the displacement bound. -/
theorem probe_deriv {d : ℕ} [NeZero d] {C : ℝ} {g : D d} (hg : ctrl C g) (x y : E d) :
    ‖fderiv ℝ (g : E d → E d) x - fderiv ℝ (g : E d → E d) y‖ ≤ C * dist x y := by
  have hr : 2 ≤ d + 1 := Nat.succ_le_succ (Nat.one_le_iff_ne_zero.mpr (NeZero.ne d))
  have hd := hg.1.regular.differentiable (by simp)
  have h₁ : ContDiff ℝ 1 (fderiv ℝ ((g : E d → E d) - id)) :=
    ((Critical.Calculus.lower hg.1.regular hr).sub contDiff_id).fderiv_right (by norm_num)
  have h₂ (z : E d) : ‖fderiv ℝ (fderiv ℝ ((g : E d → E d) - id)) z‖ ≤ C :=
    (Critical.Calculus.size_mono hg.1.size hr le_rfl z).next.next.value
  have h := (convex_univ (𝕜 := ℝ) (E := E d)).norm_image_sub_le_of_norm_fderiv_le
    (fun u _ => h₁.differentiable (by simp) u) (fun u _ => h₂ u) (mem_univ y) (mem_univ x)
  rw [fderiv_sub (hd x) differentiableAt_id, fderiv_sub (hd y) differentiableAt_id,
    fderiv_id, fderiv_id, sub_sub_sub_cancel_right, ← dist_eq_norm x y] at h
  exact h

/-- The first-order expansion on a probe cell has a uniform quadratic error. -/
theorem probe_taylor {d : ℕ} [NeZero d] {C : ℝ} {g : D d} (hg : ctrl C g) (x y : E d) :
    ‖g x - g y - (fderiv ℝ (g : E d → E d) y) (x - y)‖ ≤ C * dist x y ^ 2 := by
  have hd := hg.1.regular.differentiable (by simp)
  have hb (z : E d) (hz : z ∈ closedBall y (dist x y)) :
      ‖fderiv ℝ (g : E d → E d) z - fderiv ℝ (g : E d → E d) y‖ ≤ C * dist x y :=
    (probe_deriv hg z y).trans (mul_le_mul_of_nonneg_left (mem_closedBall.mp hz) hg.1.nonneg)
  have h := (convex_closedBall y (dist x y)).norm_image_sub_le_of_norm_fderiv_le'
    (fun z _ => hd z) hb (mem_closedBall_self dist_nonneg) (mem_closedBall.mpr le_rfl)
  rwa [← dist_eq_norm x y, mul_assoc, ← sq] at h

end HTFamily.P
