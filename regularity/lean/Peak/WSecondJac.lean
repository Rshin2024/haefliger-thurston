import Peak.CGroup
import Peak.CDet

/-! Pulling a Jacobian bound back from a mask to an inverse probe. -/
noncomputable section
namespace Peak

theorem ctrl.jac_inv_apply {d : Shape} {C : ℝ} {g : D d} (h : ctrl C g) (x : E d) :
    (jac g⁻¹ x)⁻¹ = jac g (g⁻¹ x) := by
  have hj := jac_mul h h.inv x
  have hi : jac (1 : D d) x = 1 := by
    change (fderiv ℝ (id : E d → E d) x).det = 1
    rw [fderiv_id]
    exact LinearMap.det_id
  rw [mul_inv_cancel, hi] at hj
  apply (mul_right_cancel₀ (h.inv.det_ne_zero x))
  exact (inv_mul_cancel₀ (h.inv.det_ne_zero x)).trans hj

end Peak
