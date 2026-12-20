import Peak.WBase
import Peak.SCost

/-! Basic tensor estimates and the amplitude of the identity actor. -/
noncomputable section
namespace Peak
variable {d : Shape}

theorem norm_power_le (v : E d) : ‖power v‖ ≤ ‖v‖^d.d := by
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ ‖v‖^d.d)).mpr
  intro l
  unfold power
  calc
    _ = ∏ j, ‖v (l j)‖ := by rw [norm_prod]
    _ ≤ ∏ _j : Fin d.d, ‖v‖ :=
      Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun _ _ => PiLp.norm_apply_le v _)
    _ = _ := by simp

theorem ampT_id {θ : E d} (hθ : ‖θ‖ = 1) :
    ampT (ContinuousLinearMap.id ℝ (E d)) θ = power θ := by
  have he : trans (ContinuousLinearMap.id ℝ (E d)) θ = θ := by
    rw [r_trans_adjoint, ContinuousLinearMap.adjoint_id]
    rfl
  funext l
  rw [ampT, show (ContinuousLinearMap.id ℝ (E d)).det = 1 from LinearMap.det_id, he, dual, hθ, one_pow, inv_one, one_smul, one_mul]

theorem dot_ampT_id {θ : E d} (hθ : ‖θ‖ = 1) :
    dot (ampT (ContinuousLinearMap.id ℝ (E d)) θ)
        (ampT (ContinuousLinearMap.id ℝ (E d)) θ) = 1 := by
  rw [ampT_id hθ, s_dot_power, hθ, one_pow]

end Peak
