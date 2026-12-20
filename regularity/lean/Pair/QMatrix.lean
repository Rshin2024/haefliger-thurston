import Pair.QDefs
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-! # The action on Euclidean frequency space -/
noncomputable section
namespace HTPair
open MeasureTheory Set
open scoped ENNReal
variable {d : Shape} {G : Type} [Group G] {F : Fin d.p → G} {flatG : G → Prop}

private theorem cost_adjoint_det (A : Matrix d) :
    (ContinuousLinearMap.adjoint A).det = A.det := by
  let v := EuclideanSpace.basisFun (I d) ℝ
  change LinearMap.det (ContinuousLinearMap.adjoint A).toLinearMap = LinearMap.det A.toLinearMap
  rw [← ContinuousLinearMap.adjoint_toLinearMap, ← LinearMap.det_toMatrix v.toBasis,
    LinearMap.toMatrix_adjoint, _root_.Matrix.det_conjTranspose, LinearMap.det_toMatrix,
    star_trivial]


theorem q_trans_adjoint (A : Matrix d) (θ : E d) :
    trans A θ = ContinuousLinearMap.adjoint A θ := by
  ext i
  change inner ℝ θ (A (basis i)) = (ContinuousLinearMap.adjoint A θ) i
  rw [← ContinuousLinearMap.adjoint_inner_left]
  simp [basis, EuclideanSpace.inner_single_right]

theorem q_trans_inner (A : Matrix d) (θ x : E d) :
    inner ℝ (trans A θ) x = inner ℝ θ (A x) := by
  rw [q_trans_adjoint, ContinuousLinearMap.adjoint_inner_left]


namespace Dynamics
variable (P : Dynamics d G)


theorem cov_cont (g : G) (y : P.Y) : Continuous (P.cov g y) := by
  unfold cov
  simp_rw [q_trans_adjoint]
  exact (ContinuousLinearMap.adjoint _).continuous

set_option maxHeartbeats 600000 in
theorem cov_meas (g : G) : Measurable (fun x : P.X => P.cov g x.1 x.2) := by
  have h : Continuous (fun x : P.X => trans (P.A g⁻¹ x.1) x.2) := by
    simp_rw [q_trans_adjoint]
    exact (ContinuousLinearMap.adjoint.continuous.comp ((P.A_cont g⁻¹).comp
      continuous_fst)).clm_apply continuous_snd
  let l : P.X → P.X := fun x => (P.T g x.1, x.2)
  have ml : Measurable l := ((P.T_meas g).comp measurable_fst).prodMk measurable_snd
  change Measurable ((fun x : P.X => trans (P.A g⁻¹ x.1) x.2) ∘ l)
  exact h.measurable.comp ml

theorem J_one (y : P.Y) : P.J 1 y = 1 := by
  rw [J, P.A_one]
  exact LinearMap.det_id

theorem J_mul (g h : G) (y : P.Y) :
    P.J (g*h) y = P.J g (P.T h y) * P.J h y := by
  rw [J,P.A_mul]
  exact LinearMap.det_comp _ _

theorem J_pos (g : G) (y : P.Y) : 0 < P.J g y := P.A_pos g y

theorem J_inv (g : G) (y : P.Y) : P.J g⁻¹ (P.T g y) = (P.J g y)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← P.J_mul, inv_mul_cancel, P.J_one]

theorem cov_one (y : P.Y) (ξ : E d) : P.cov 1 y ξ = ξ := by
  apply ext_inner_right ℝ
  intro z
  rw [cov, inv_one,P.A_one, q_trans_inner]
  rfl

theorem cov_mul (g h : G) (y : P.Y) (ξ : E d) :
    P.cov (g*h) y ξ = P.cov g (P.T h y) (P.cov h y ξ) := by
  apply ext_inner_right ℝ
  intro z
  simp only [cov, mul_inv_rev, P.T_mul, P.A_mul, q_trans_inner]
  rw [← P.T_mul,inv_mul_cancel,P.T_one]
  rfl

end Dynamics
end HTPair
