import MotionPerturb

/-! A family of uniformly bounded splittings and quotient actions
on its transverse factors. No estimates involving angles occur. -/
noncomputable section
namespace HaefligerThurston.Motion
open Rapid Filter Real Set Metric ThinArray ThinArray.Internal
open scoped ContDiff RealInnerProductSpace
variable {I E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : I → E → F} {u : I → E → E} {a : Weight I} {n : ℕ} {b c : ℝ}

structure Charts (I E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] where
  frame : I → E ≃L[ℝ] ℝ × F
  C : ℝ
  ample : 1 ≤ C
  out : ∀ i, ‖(frame i).toContinuousLinearMap‖ ≤ C
  back : ∀ i, ‖(frame i).symm.toContinuousLinearMap‖ ≤ C

namespace Charts
variable (q : Charts I E F)

def axis (i : I) (t : ℝ) := (q.frame i).symm (t,0)
def enter (i : I) : F →L[ℝ] E := (q.frame i).symm.toContinuousLinearMap.comp (put F)
def leave (i : I) : E →L[ℝ] F := (proj F).comp (q.frame i).toContinuousLinearMap
def normal (i : I) := (ContinuousLinearMap.fst ℝ ℝ F).comp (q.frame i).toContinuousLinearMap

lemma nn : 0≤q.C := zero_le_one.trans q.ample

lemma enter_norm (i : I) : ‖q.enter i‖ ≤ q.C :=
  (ContinuousLinearMap.opNorm_comp_le ..).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (put_norm _)).trans (q.back i))

lemma leave_norm (i : I) : ‖q.leave i‖ ≤ q.C :=
  (ContinuousLinearMap.opNorm_comp_le ..).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (proj_norm _)).trans (q.out i))

lemma axis_linear (i : I) (t : ℝ) : q.axis i t = t • q.axis i 1 := by
  rw [axis,axis,←map_smul]
  simp

lemma leaves (i : I) (z : E) (r : ℝ) : q.leave i (z + q.axis i r) = q.leave i z := by
  change (q.frame i (z + (q.frame i).symm (r,0))).2 = _
  rw [map_add,ContinuousLinearEquiv.apply_symm_apply,Prod.snd_add,add_zero]
  rfl

lemma recovers (i : I) (x : F) : q.leave i (q.enter i x) = x :=
  congrArg Prod.snd ((q.frame i).apply_symm_apply (0,x))

lemma split (i : I) (z : E) :
    q.enter i (q.leave i z) + q.axis i (q.normal i z) = z := by
  apply (q.frame i).injective
  change q.frame i ((q.frame i).symm (0,(q.frame i z).2) +
    (q.frame i).symm ((q.frame i z).1,0)) = _
  rw [map_add,ContinuousLinearEquiv.apply_symm_apply,ContinuousLinearEquiv.apply_symm_apply]
  ext <;> simp

end Charts
end HaefligerThurston.Motion
