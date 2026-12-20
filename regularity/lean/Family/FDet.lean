import Family.Base
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! Rank-one Jacobian on a neighborhood of a cell. -/

noncomputable section
namespace HTFamily.F
open scoped Topology

variable {d : ℕ} [NeZero d]

theorem det_update (u : Scalar d) (θ : E d) (f : D d) (y : E d)
    (hu : ContDiff ℝ (d+1) u)
    (hf : (f : E d → E d) =ᶠ[𝓝 y] (fun z => z + u z • θ)) :
    jac f y = 1 + fderiv ℝ u y θ := by
  have du : DifferentiableAt ℝ u y :=
    hu.of_succ.differentiable (by simp [NeZero.ne d]) y
  have df : HasFDerivAt (fun z => z + u z • θ)
      (ContinuousLinearMap.id ℝ (E d) + (fderiv ℝ u y).smulRight θ) y :=
    (hasFDerivAt_id y).add (du.hasFDerivAt.smul_const θ)
  let A := LinearMap.toSpanSingleton ℝ (E d) θ
  let B := (fderiv ℝ u y).toLinearMap
  let b := PiLp.basisFun 2 ℝ (I d)
  let c := Module.Basis.singleton Unit ℝ
  rw [jac, hf.fderiv_eq, df.fderiv]
  change LinearMap.det ((LinearMap.id : E d →ₗ[ℝ] E d) + A.comp B) = _
  rw [← LinearMap.det_toMatrix b, map_add, LinearMap.toMatrix_id,
    LinearMap.toMatrix_comp b c b, _root_.Matrix.det_one_add_mul_comm,
    ← LinearMap.toMatrix_comp c b c, ← LinearMap.toMatrix_id c, ← map_add,
    LinearMap.det_toMatrix, LinearMap.det_ring]
  simp [A, B]

end HTFamily.F
