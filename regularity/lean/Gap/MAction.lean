import Gap.MJac
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-! # Real half-density pullback in the projective line chart -/
noncomputable section
namespace Gap
open Critical.Spectral MeasureTheory Filter
open scoped InnerProductSpace

/-- Pullback, with the identity as default on unused matrices. -/
def V (A : Mat ℝ) : Op := by
  classical
  exact if h : A.det = 1 then MatGroup.representation (volume : Measure ℝ) (homMat A h)⁻¹ else 1

theorem V_def {A : Mat ℝ} (ha : A.det = 1) :
    V A = MatGroup.representation (volume : Measure ℝ) (homMat A ha)⁻¹ := by
  rw [V,dite_eq_left ha]

theorem V_one : V 1 = 1 := by
  rw [V_def Mat.det_one,homMat_one,inv_one,map_one]

theorem V_mul {A B : Mat ℝ} (ha : A.det = 1) (hb : B.det = 1) :
    V (A*B) = V B * V A := by
  have hc : (A*B).det = 1 := by rw [Mat.det_mul,ha,hb,mul_one]
  rw [V_def hc,V_def ha,V_def hb,homMat_mul ha hb hc,mul_inv_rev,map_mul]

theorem V_norm {A : Mat ℝ} (ha : A.det = 1) (x : H) : ‖V A x‖ = ‖x‖ := by
  rw [V_def ha]
  exact MatGroup.representation_norm _ _ _

theorem V_inner {A : Mat ℝ} (ha : A.det = 1) (x y : H) :
    ⟪V A x, V A y⟫_ℝ = ⟪x,y⟫_ℝ := by
  let W : H →ₗᵢ[ℝ] H := ⟨(V A).toLinearMap,V_norm ha⟩
  exact W.inner_map_map x y

theorem V_adjoint {A : Mat ℝ} (ha : A.det = 1) (x y : H) :
    ⟪V A x,y⟫_ℝ = ⟪x,V A.adj y⟫_ℝ := by
  have hb : A.adj.det = 1 := (Mat.det_adj _).trans ha
  have hi : V A * V A.adj = 1 := by
    rw [← V_mul hb ha, Mat.adj_mul_of_det ha, V_one]
  rw [← V_inner ha x (V A.adj y)]
  exact congrArg (fun z : H => ⟪V A x,z⟫_ℝ) (DFunLike.congr_fun hi.symm y)

theorem V_apply_rep_ae {A : Mat ℝ} (ha : A.det = 1) (x : H) (f : ℝ → ℝ)
    (hf : ⇑x =ᵐ[volume] f) :
    ∀ᵐ t ∂(volume : Measure ℝ), V A x t = |A.den t|⁻¹ * f (A.mob t) := by
  rw [V_def ha]
  have he := MatGroup.representation_spec volume (homMat A ha)⁻¹ x
  rw [inv_inv] at he
  filter_upwards [he, MatGroup.domain_conull volume (homMat A ha),
    MatGroup.act_ae volume (homMat A ha) hf] with t ht hd hs
  change MatGroup.denom (homMat A ha) t ≠ 0 at hd
  rw [homMat_denom ha] at hd
  rw [ht, MatGroup.pull, homMat_halfJac ha hd, hs, homMat_act ha]

end Gap
