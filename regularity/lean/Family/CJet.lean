import Family.CEntry
import Family.CGroup

/-! Positive derivative orders of an actor and the Lipschitz bounds on its lower jets. -/

noncomputable section
namespace HTFamily

theorem small_deriv_jet {d : ℕ} [NeZero d] {R a : ℝ} {f : D d}
    (hf : Critical.Small (d+1) R a f) (x : E d) (j : ℕ) (hj : 1 ≤ j) (hd : j ≤ d) :
    ‖iteratedFDeriv ℝ j (fderiv ℝ (f : E d → E d)) x‖ ≤ a := by
  have h := hf.size x (j+1) (Nat.succ_le_succ hd)
  have hr : ContDiff ℝ d (fderiv ℝ (f : E d → E d)) := hf.regular.fderiv_right (by simp)
  have he : fderiv ℝ ((f : E d → E d) - id) =
      fderiv ℝ (f : E d → E d) - (fun _ => ContinuousLinearMap.id ℝ (E d)) := by
    funext y
    rw [fderiv_sub (hf.regular.differentiable (by simp) y) differentiableAt_id, fderiv_id,
      Pi.sub_apply]
  rwa [← norm_iteratedFDeriv_fderiv, he,
    iteratedFDeriv_sub (Critical.Calculus.lower hr hd) contDiff_const,
    iteratedFDeriv_const_of_ne (Nat.ne_of_gt hj), sub_zero] at h

variable {d : ℕ} [NeZero d] {f : D d} {C : ℝ}

theorem ctrl.jet_lip (hf : ctrl C f) (j : ℕ) (hj : 1 ≤ j) (hd : j ≤ d) (x y : E d) :
    ‖iteratedFDeriv ℝ j (f : E d → E d) x - iteratedFDeriv ℝ j (f : E d → E d) y‖ ≤
      C * dist x y := by
  have hD : Differentiable ℝ (iteratedFDeriv ℝ j (f : E d → E d)) :=
    hf.1.regular.differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_of_le hd)
  have hb (z : E d) : ‖fderiv ℝ (iteratedFDeriv ℝ j (f : E d → E d)) z‖ ≤ C := by
    rw [norm_fderiv_iteratedFDeriv, ← norm_iteratedFDeriv_fderiv]
    exact small_deriv_jet hf.1 z j hj hd
  rw [dist_eq_norm]
  exact (convex_univ (𝕜 := ℝ) (E := E d)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hD z) (fun z _ => hb z) (Set.mem_univ y) (Set.mem_univ x)

theorem ctrl.jet_bound (hf : ctrl C f) (j : ℕ) (hj : 1 ≤ j) (hd : j ≤ d) (x : E d) :
    ‖iteratedFDeriv ℝ j (f : E d → E d) x‖ ≤ C + 1 := by
  by_cases h : j = 1
  · rw [h, norm_iteratedFDeriv_one]
    exact hf.fderiv_bound x
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj)
  rw [← norm_iteratedFDeriv_fderiv]
  exact (small_deriv_jet hf.1 x k (by omega) (by omega)).trans
    (le_add_of_nonneg_right zero_le_one)

end HTFamily
