import OrthoBarRight

/-!
# Pointed equivalence of the path fibers

A pointed left and a pointed right homotopy inverse are homotopic
relative to the marked point. Thus the same two maps work throughout.
-/
noncomputable section
namespace HaefligerThurston.Geometric.OrthoBar
open scoped Topology unitInterval

section
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {f g : C(X,Y)} {x : X} {z : Z}

def after (h : f.HomotopyRel g {x}) (v : C(Y,Z)) :
    (v.comp f).HomotopyRel (v.comp g) {x} where
  toFun p := v (h p)
  continuous_toFun := v.continuous.comp h.continuous
  map_zero_left a := congrArg v (h.apply_zero a)
  map_one_left a := congrArg v (h.apply_one a)
  prop' s _ e := congrArg v (h.eq_fst s e)

def before (h : f.HomotopyRel g {x}) (u : C(Z,X)) (hu : u z = x) :
    (f.comp u).HomotopyRel (g.comp u) {z} where
  toFun p := h (p.1,u p.2)
  continuous_toFun := h.continuous.comp (continuous_fst.prodMk (u.continuous.comp continuous_snd))
  map_zero_left a := h.apply_zero (u a)
  map_one_left a := h.apply_one (u a)
  prop' := by
    intro s p hp
    have ep : p = z := hp
    subst p
    exact h.eq_fst s (x:=u z) hu

end

def inverseHomotopy (n : ℕ) : (alternative n).HomotopyRel (toLinear n) {orthogonalPoint n} :=
  (before (leftHomotopy n) (alternative n) (alternative_fixed n)).trans
    (after (rightAuxiliary n) (toLinear n)).symm

def rightHomotopy (n : ℕ) : (ContinuousMap.id (OrthogonalFiber n)).HomotopyRel
    ((toOrthogonal n).comp (toLinear n)) {orthogonalPoint n} :=
  (rightAuxiliary n).trans (after (inverseHomotopy n) (toOrthogonal n))

def fiberEquiv (n : ℕ) : ContinuousMap.HomotopyEquiv (Framed n) (OrthogonalFiber n) where
  toFun := toOrthogonal n
  invFun := toLinear n
  left_inv := ⟨(leftHomotopy n).toHomotopy.symm⟩
  right_inv := ⟨(rightHomotopy n).toHomotopy.symm⟩

end HaefligerThurston.Geometric.OrthoBar
