import Uniform.Transfer
import FiniteDirect.GermBall
import FiniteDirect.ClosedFill

/-! # Free homotopy invariance of extending a prescribed sphere map -/
noncomputable section
namespace RegularityProfile
open FiniteOrderTools FiniteOrderTools.FiniteGerms
open scoped Topology unitInterval

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {k : ℕ}

private def shrinkSphere (k : ℕ) : C(I × Sphere k,Disk k) := {
    toFun p := ⟨(1-p.1.val) • p.2.val,by
      rw [mem_closedBall_zero_iff,norm_smul,
        mem_sphere_zero_iff_norm.mp p.2.property,
        Real.norm_of_nonneg (sub_nonneg.mpr p.1.property.2),mul_one]
      exact sub_le_self _ p.1.property.1⟩
    continuous_toFun := by fun_prop }

theorem Bounds.null {f : C(Sphere k,X)} (h : Bounds f) :
    ∃ c, f.Homotopic (ContinuousMap.const _ c) := by
  obtain ⟨g,hg⟩ := h
  let c : Disk k := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  refine ⟨g c, ⟨⟨g.comp (shrinkSphere k), ?_, ?_⟩⟩⟩
  · intro z
    refine Eq.trans (congrArg g ?_) (hg z)
    apply Subtype.ext
    change (1 - (0 : ℝ)) • z.val = z.val
    rw [sub_zero, one_smul]
  · intro z
    refine congrArg g (show shrinkSphere k (1,z) = c from ?_)
    apply Subtype.ext
    change (1 - (1 : ℝ)) • z.val = 0
    rw [sub_self,zero_smul]

theorem bounds_of_null {f : C(Sphere k,X)} {x : X}
    (h : f.Homotopic (ContinuousMap.const _ x)) : Bounds f := by
  let r : C(Hur.SphereGlue.Edge k,Sphere k) := ⟨sphereHomeo k,(sphereHomeo k).continuous⟩
  have a := h.symm.comp (ContinuousMap.Homotopic.refl r)
  obtain ⟨H⟩ := a
  apply (extends_ball_iff f).mpr
  exact FiniteOrderTools.Closed.Extension.exists_extension (x := x) (f.comp r)
    H.toContinuousMap H.apply_zero H.apply_one

theorem Bounds.homotopic {f g : C(Sphere k,X)} (hg : Bounds g)
    (h : f.Homotopic g) : Bounds f := by
  obtain ⟨c,hc⟩ := hg.null
  exact bounds_of_null (h.trans hc)

theorem Bounds.post {f : C(Sphere k,X)} (h : Bounds f) (u : C(X,Y)) :
    Bounds (u.comp f) := by
  obtain ⟨g,hg⟩ := h
  exact ⟨u.comp g,fun z => congrArg u (hg z)⟩

#print axioms bounds_of_null
#print axioms Bounds.homotopic
end RegularityProfile
