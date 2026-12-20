import Pair.QMatrix

/-! Scaling of Lebesgue measure by the inverse transpose. -/
noncomputable section
namespace HTPair
open MeasureTheory Set
open scoped ENNReal
variable {d : Shape} {G : Type} [Group G] {F : Fin d.p → G} {flatG : G → Prop}

private theorem q_adjoint_det (A : Matrix d) :
    (ContinuousLinearMap.adjoint A).det = A.det := by
  let v := EuclideanSpace.basisFun (I d) ℝ
  change LinearMap.det (ContinuousLinearMap.adjoint A).toLinearMap = LinearMap.det A.toLinearMap
  rw [← ContinuousLinearMap.adjoint_toLinearMap, ← LinearMap.det_toMatrix v.toBasis,
    LinearMap.toMatrix_adjoint, _root_.Matrix.det_conjTranspose, LinearMap.det_toMatrix,
    star_trivial]


lemma density_pos (d : Shape) (ξ : E d) : 0 < density d ξ :=
  add_pos_of_pos_of_nonneg zero_lt_one (pow_nonneg (norm_nonneg _) _)

instance scaled_sigma (d : Shape) : SigmaFinite (scaled d) := by
  unfold scaled
  rw [← ENNReal.coe_toNNReal (ENNReal.inv_ne_top.mpr (mass_pos d).ne')]
  change SigmaFinite (((mass d)⁻¹).toNNReal • (volume : Measure (E d)))
  infer_instance

namespace Dynamics
variable (P : Dynamics d G)

theorem cov_map (g : G) (y : P.Y) :
    Measure.map (P.cov g y) (scaled d) = ENNReal.ofReal (P.J g y) • scaled d := by
  let L := (ContinuousLinearMap.adjoint (P.A g⁻¹ (P.T g y))).toLinearMap
  have hL : (P.cov g y) = (L : E d → E d) :=
    funext fun _ => q_trans_adjoint _ _
  have hdet : LinearMap.det L = (P.J g y)⁻¹ :=
    (q_adjoint_det _).trans (P.J_inv _ _)
  have hne : LinearMap.det L ≠ 0 := by rw [hdet]; exact inv_ne_zero (P.J_pos g y).ne'
  have h := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (E d)) hne
  rw [hdet, inv_inv, abs_of_pos (P.J_pos g y)] at h
  rw [hL,scaled,Measure.map_smul,h,smul_comm]

end Dynamics
end HTPair
