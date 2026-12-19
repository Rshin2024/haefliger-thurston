import MotionStable
import FourierSlotFrames
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! Choose the orientation of each splitting by the sign of its
transition from a fixed reference. Reflection changes only the first axis. -/
noncomputable section
namespace HaefligerThurston.Motion
open Rapid Filter Real Set Metric ThinArray ThinArray.Internal
open scoped ContDiff RealInnerProductSpace
variable {I E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : I → E → F} {u : I → E → E} {a : Weight I} {n : ℕ} {b c : ℝ}

open Smooth Fourier Fourier.Slot
open Module
variable {ι : Type} [Fintype ι] [DecidableEq ι]
    

def det (u : E ≃L[ℝ] E) : ℝ := LinearMap.det u.toLinearEquiv.toLinearMap

lemma det_ne (u : E ≃L[ℝ] E) : det u ≠ 0 := by
  change LinearMap.det u.toLinearEquiv.toLinearMap ≠ 0
  rw [←LinearEquiv.coe_det]
  exact Units.ne_zero _

lemma det_mul (u v : E ≃L[ℝ] E) : det (u.trans v) = det v * det u :=
  LinearMap.det_comp _ _

lemma det_symm (u : E ≃L[ℝ] E) (e : 0<det u) : 0<det u.symm := by
  have a : det u.symm * det u = 1 := by
    rw [←det_mul]
    have e : (u.trans u.symm).toLinearEquiv.toLinearMap = LinearMap.id :=
      LinearMap.ext (fun x => u.symm_apply_apply x)
    rw [det,e,LinearMap.det_id]
  exact pos_of_mul_pos_left (a.symm ▸ zero_lt_one) e.le

lemma det_change (u : E ≃L[ℝ] E) (v : E ≃L[ℝ] F) :
    det ((v.symm.trans u).trans v) = det u := LinearMap.det_conj _ v.toLinearEquiv

def flip (u : Axis ι) := Submodule.reflection (ℝ ∙ u.vector)ᗮ

omit [DecidableEq ι] in
lemma flip_det (u : Axis ι) : det (flip u).toContinuousLinearEquiv = -1 := by
  have h : u.vector ≠ 0 := by
    intro t
    have e := u.unit
    rw [t,norm_zero] at e
    exact zero_ne_one e
  change LinearMap.det (Submodule.reflection (ℝ ∙ u.vector)ᗮ).toLinearMap = _
  rw [Submodule.det_reflection,Submodule.orthogonal_orthogonal,finrank_span_singleton h,pow_one]

variable (o : ι)

lemma sent_flip (u : Axis ι) :
    ((flip u).trans (Boxes.turn u o)) (-u.vector) = (Boxes.target o).vector := by
  rw [LinearIsometryEquiv.trans_apply,flip,map_neg,
    Submodule.reflection_orthogonalComplement_singleton_eq_neg,neg_neg,Boxes.sends]

end HaefligerThurston.Motion
