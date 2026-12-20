import Family.Base

/-! Uniform first and second derivative bounds for the family of actors. -/

noncomputable section
namespace HTFamily

variable {d : ℕ} [NeZero d] {f : D d} {C : ℝ}

omit [NeZero d] in
theorem ctrl.fderiv_bound (hf : ctrl C f) (x : E d) :
    ‖fderiv ℝ (f : E d → E d) x‖ ≤ C + 1 := by
  have h := Critical.Calculus.positive_jet hf.1.regular (hf.1.size x) 1 le_rfl
    (Nat.succ_le_succ (Nat.zero_le d))
  rwa [norm_iteratedFDeriv_one, pow_one] at h

theorem ctrl.fderiv2_bound (hf : ctrl C f) (x : E d) :
    ‖fderiv ℝ (fderiv ℝ (f : E d → E d)) x‖ ≤ C := by
  have h := hf.1.size x (1+1) (Nat.succ_le_succ (NeZero.one_le : 1 ≤ d))
  have he : fderiv ℝ ((f : E d → E d) - id) =
      fun y => fderiv ℝ (f : E d → E d) y - ContinuousLinearMap.id ℝ (E d) := by
    funext y
    rw [fderiv_sub (hf.1.regular.differentiable (by simp) y) differentiableAt_id, fderiv_id]
  rwa [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one, he, fderiv_sub_const] at h

theorem ctrl.fderiv_lip (hf : ctrl C f) (x y : E d) :
    ‖fderiv ℝ (f : E d → E d) x - fderiv ℝ (f : E d → E d) y‖ ≤ C * dist x y := by
  have hr := Critical.Calculus.lower hf.1.regular (Nat.succ_le_succ (NeZero.one_le : 1 ≤ d))
  have hd : ContDiff ℝ 1 (fderiv ℝ (f : E d → E d)) := hr.fderiv_right (by norm_num)
  rw [dist_eq_norm]
  exact (convex_univ (𝕜 := ℝ) (E := E d)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hd.differentiable (by simp) z) (fun z _ => hf.fderiv2_bound z)
    (Set.mem_univ y) (Set.mem_univ x)

omit [NeZero d] in
theorem ctrl.dist_le (hf : ctrl C f) (x y : E d) :
    dist (f x) (f y) ≤ (C + 1) * dist x y := by
  rw [dist_eq_norm, dist_eq_norm]
  exact (convex_univ (𝕜 := ℝ) (E := E d)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hf.1.regular.differentiable (by simp) z) (fun z _ => hf.fderiv_bound z)
    (Set.mem_univ y) (Set.mem_univ x)

omit [NeZero d] in
private theorem entry_abs_le (L : Matrix d) (j i : I d) :
    |(L (basis i)) j| ≤ ‖L‖ := by
  rw [← Real.norm_eq_abs]
  refine (PiLp.norm_apply_le (L (basis i)) j).trans ?_
  simpa [basis] using L.le_opNorm (basis i)

theorem uniformD.lip_entry {g : Maps d} (hg : uniformD g) (j i : I d) :
    lip (fun n x => (fderiv ℝ (g n : E d → E d) x (basis i)) j) := by
  obtain ⟨A, hA, hc⟩ := hg
  refine ⟨A + 1, le_add_of_nonneg_left (zero_le_one.trans hA), ?_, ?_⟩
  · intro n x
    exact (entry_abs_le _ j i).trans ((hc n).fderiv_bound x)
  · intro n x y
    have hl := (hc n).fderiv_lip x y
    have hA' : A ≤ A + 1 := le_add_of_nonneg_right zero_le_one
    refine le_trans ?_ (hl.trans (mul_le_mul_of_nonneg_right hA' dist_nonneg))
    exact entry_abs_le (fderiv ℝ (g n : E d → E d) x - fderiv ℝ (g n : E d → E d) y) j i

end HTFamily
