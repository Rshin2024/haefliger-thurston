import Peak.SBase
import Peak.SPolar
import Peak.RMatrixCore

/-! Tensor norms and the angular mean of the inverse radial power. -/
noncomputable section
namespace Peak
open MeasureTheory
variable {d : Shape}

private theorem cost_adjoint_det (A : Matrix d) :
    (ContinuousLinearMap.adjoint A).det = A.det := by
  let v := EuclideanSpace.basisFun (I d) ℝ
  change LinearMap.det (ContinuousLinearMap.adjoint A).toLinearMap = LinearMap.det A.toLinearMap
  rw [← ContinuousLinearMap.adjoint_toLinearMap, ← LinearMap.det_toMatrix v.toBasis,
    LinearMap.toMatrix_adjoint, _root_.Matrix.det_conjTranspose, LinearMap.det_toMatrix,
    star_trivial]

theorem s_dot_power (v : E d) :
    dot (power v) (power v) = ‖v‖ ^ (2*d.d) := by
  rw [pow_mul, EuclideanSpace.real_norm_sq_eq, Fintype.sum_pow]
  simp only [dot, power, sq, Finset.prod_mul_distrib]

private theorem cost_norm_dual (v : E d) : ‖dual v‖ = ‖v‖⁻¹ := by
  by_cases hv : v = 0
  · simp [hv, dual]
  have hp := norm_pos_iff.mpr hv
  rw [dual, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (‖v‖ ^ 2)⁻¹)]
  field_simp

/-- The radial power uses the ambient dimension, regardless of the tensor order. -/
theorem s_polar {C : ℝ} {A : Matrix d} (hA : MatOK C A) :
    sAvg (fun x : SDir d => sPower A x.val) = A.det⁻¹ := by
  have hd := cost_adjoint_det A
  have hp : 0 < (ContinuousLinearMap.adjoint A).det := hd.symm ▸ hA.pos
  have hpolar : (∫ x : SDir d, (‖ContinuousLinearMap.adjoint A x.val‖ ^ d.n)⁻¹
      ∂sMeasure d) = (sMeasure d).real Set.univ / A.det := by
    rw [polar_integral _ hp.ne', abs_of_pos hp, hd]
  let : NeZero (sMeasure d) := ⟨(volume : Measure (E d)).toSphere_ne_zero⟩
  have harea : 0 < (sMeasure d).real Set.univ := measureReal_univ_pos
  unfold sAvg
  simp_rw [sPower, cost_norm_dual, inv_pow, r_trans_adjoint]
  rw [hpolar, div_eq_mul_inv _ A.det, mul_comm, mul_div_cancel_right₀ _ harea.ne']

end Peak
