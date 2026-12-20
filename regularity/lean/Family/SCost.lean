import Family.SBase
import Family.SPolar
import Family.RMatrixCore

/-! The angular mean of the diagonal tensor cost. -/
noncomputable section
namespace HTFamily
open MeasureTheory
variable {d : ℕ}

private theorem cost_adjoint_det (A : Matrix d) :
    (ContinuousLinearMap.adjoint A).det = A.det := by
  let v := EuclideanSpace.basisFun (I d) ℝ
  change LinearMap.det (ContinuousLinearMap.adjoint A).toLinearMap = LinearMap.det A.toLinearMap
  rw [← ContinuousLinearMap.adjoint_toLinearMap, ← LinearMap.det_toMatrix v.toBasis,
    LinearMap.toMatrix_adjoint, _root_.Matrix.det_conjTranspose, LinearMap.det_toMatrix,
    star_trivial]

private theorem cost_dot_power (v : E d) :
    dot (power v) (power v) = ‖v‖ ^ (2*d) := by
  rw [pow_mul, EuclideanSpace.real_norm_sq_eq, Fintype.sum_pow]
  simp only [dot, power, sq, Finset.prod_mul_distrib]

private theorem cost_norm_dual (v : E d) : ‖dual v‖ = ‖v‖⁻¹ := by
  by_cases hv : v = 0
  · simp [hv, dual]
  have hp := norm_pos_iff.mpr hv
  rw [dual, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (‖v‖ ^ 2)⁻¹)]
  field_simp

theorem sCost_formula (A : Matrix d) (θ : E d) :
    sameCost A θ = A.det ^ 2 * (‖trans A θ‖ ^ (2*d))⁻¹ - A.det := by
  let v := dual (trans A θ)
  have hw : dot (ampT A θ) (ampT A θ) = A.det ^ 2 * dot (power v) (power v) := by
    unfold dot
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (A.det * power v i) * (A.det * power v i) = _
    ring
  rw [sameCost, hw, cost_dot_power, cost_norm_dual, inv_pow]

/-- The determinant weight exactly cancels the average radial tensor factor. -/
theorem cost_zero {d : ℕ} [NeZero d] {C : ℝ} {A : Matrix d} (hA : MatOK C A) :
    sAvg (fun x : SDir d => sameCost A x.val) = 0 := by
  let T := ContinuousLinearMap.adjoint A
  have hd : T.det = A.det := cost_adjoint_det A
  have hp : 0 < T.det := hd.symm ▸ hA.pos
  have hn (x : SDir d) : T x.val ≠ 0 := by
    intro hx
    have h := hA.lower x.val
    rw [sDir_unit, r_trans_adjoint, hx, norm_zero, mul_zero] at h
    exact (not_le_of_gt zero_lt_one) h
  have hc : Continuous (fun x : SDir d => (‖T x.val‖ ^ (2*d))⁻¹) := by
    apply Continuous.inv₀
    · fun_prop
    · exact fun x => pow_ne_zero _ (norm_ne_zero_iff.mpr (hn x))
  have hi : Integrable (fun x : SDir d => (‖T x.val‖ ^ (2*d))⁻¹) (sMeasure d) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpolar : (∫ x : SDir d, (‖T x.val‖ ^ (2*d))⁻¹ ∂sMeasure d) =
      (sMeasure d).real Set.univ / A.det := by
    rw [polar_integral T hp.ne', abs_of_pos hp, hd]
  unfold sAvg
  simp_rw [sCost_formula, r_trans_adjoint]
  rw [integral_sub (hi.const_mul (A.det ^ 2)) (integrable_const _),
    integral_const_mul, hpolar, integral_const, smul_eq_mul]
  have hdet := hA.pos
  rw [show A.det ^ 2 * ((sMeasure d).real Set.univ / A.det) =
    (sMeasure d).real Set.univ * A.det by field_simp, sub_self, zero_div]

end HTFamily
