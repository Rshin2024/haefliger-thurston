import Family.CGroup
import Family.CDet
import Family.CEntry
import FiniteCritical.CalculusJacobian

/-! Bounds on the Jacobians of controlled actors in dimension 2d. -/

noncomputable section
namespace HTFamily

open Metric

variable {d : ℕ} [NeZero d]

omit [NeZero d] in
private theorem ctrl.deriv_mem {C : ℝ} {f : D d} (hf : ctrl C f) (x : E d) :
    fderiv ℝ (f : E d → E d) x ∈ closedBall (0 : Matrix d) (C + 1) := by
  simpa only [mem_closedBall, dist_zero_right] using hf.fderiv_bound x

theorem jac_bound (d : ℕ) [NeZero d] (C : ℝ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {f : D d}, ctrl C f → ∀ x, jac f x ≤ A := by
  let := FiniteDimensional.proper ℝ (Matrix d)
  obtain ⟨A, hA⟩ := (isCompact_closedBall (0 : Matrix d) (C + 1)).exists_bound_of_continuousOn
    (Critical.Calculus.det_smooth (E d)).continuous.continuousOn
  refine ⟨max 1 A, le_max_left .., ?_⟩
  intro f hf x
  have hb : ‖jac f x‖ ≤ A := hA _ (hf.deriv_mem x)
  rw [Real.norm_eq_abs, abs_of_pos (hf.det_pos x)] at hb
  exact hb.trans (le_max_right ..)

theorem uniformD.lip_det {g : Maps d} (hg : uniformD g) :
    lip (fun n => jac (g n)) := by
  obtain ⟨C, hC, h⟩ := hg
  obtain ⟨A, hA, ha⟩ := jac_bound d C
  let := FiniteDimensional.proper ℝ (Matrix d)
  have hd := Critical.Calculus.det_smooth (E d)
  obtain ⟨B, hb⟩ := (isCompact_closedBall (0 : Matrix d) (C + 1)).exists_bound_of_continuousOn
    (hd.continuous_fderiv (by simp)).continuousOn
  refine ⟨max A (max 0 B * C), hA.trans (le_max_left ..), ?_, ?_⟩
  · intro n x
    exact (abs_of_pos ((h n).det_pos x)).le.trans ((ha (h n) x).trans (le_max_left ..))
  · intro n x y
    have hm := (convex_closedBall (0 : Matrix d) (C + 1)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hd.differentiable (by simp) z) hb
      ((h n).deriv_mem y) ((h n).deriv_mem x)
    rw [Real.norm_eq_abs] at hm
    refine hm.trans ?_
    refine (mul_le_mul (le_max_right 0 B) ((h n).fderiv_lip x y)
      (norm_nonneg _) (le_max_left ..)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right ..) dist_nonneg

theorem uniformD.det_lower {g : Maps d} (hg : uniformD g) :
    ∃ a : ℝ, 0 < a ∧ ∀ n x, a ≤ jac (g n) x := by
  obtain ⟨C, _, h⟩ := hg
  obtain ⟨A, hA, ha⟩ := jac_bound d C
  have hpos := zero_lt_one.trans_le hA
  refine ⟨1 / A, div_pos zero_lt_one hpos, ?_⟩
  intro n x
  have hi : jac (1 : D d) x = 1 := by
    change (fderiv ℝ (id : E d → E d) x).det = 1
    rw [fderiv_id]
    exact LinearMap.det_id
  have hcomp := jac_mul (h n).inv (h n) x
  rw [inv_mul_cancel, hi] at hcomp
  rw [div_le_iff₀ hpos, mul_comm]
  exact hcomp.le.trans (mul_le_mul_of_nonneg_right (ha (h n).inv (g n x))
    ((h n).det_pos x).le)

end HTFamily
