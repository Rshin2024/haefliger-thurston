import DerivativeAnswer
import DerivativeInjective

/-!
# Homotopy groups of the smooth derivative

Composition with the derivative induces a bijection through degree 2n
and a surjection in degree 2n+1. These maps preserve products in all
positive degrees. The assertions cover every basepoint, without a choice
of isomorphisms along paths between basepoints.
-/
noncomputable section
namespace HaefligerThurston.DerivativeLift
open scoped Topology unitInterval
open Geometric.OrthoBar
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

lemma product (f : C(X,Y)) (x : X) {i : ℕ} (j : Fin i)
    (p q : GenLoop (Fin i) X x) :
    cubeMap f rfl (GenLoop.transAt j p q) =
      GenLoop.transAt j (cubeMap f rfl p) (cubeMap f rfl q) := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro u
  simp only [cubeMap,ContinuousMap.comp_apply,GenLoop.transAt,GenLoop.copy,
    ContinuousMap.coe_mk]
  split <;> rfl

def induced (f : C(X,Y)) (x : X) (i : ℕ) :
    (π_ (i+1) X x) →* (π_ (i+1) Y (f x)) where
  toFun := classes (x:=x) f rfl (i+1)
  map_one' := by
    rw [HomotopyGroup.one_def,HomotopyGroup.one_def]
    rfl
  map_mul' a b := by
    obtain ⟨p,rfl⟩ := Quotient.exists_rep a
    obtain ⟨q,rfl⟩ := Quotient.exists_rep b
    change classes (x:=x) f rfl (i+1) (((· * ·) : _ → _ → π_ (i+1) X x) ⟦p⟧ ⟦q⟧) =
      ((· * ·) : _ → _ → π_ (i+1) Y (f x)) ⟦cubeMap f rfl p⟧ ⟦cubeMap f rfl q⟧
    rw [HomotopyGroup.mul_spec (i:=(0:Fin (i+1))),
        HomotopyGroup.mul_spec (i:=(0:Fin (i+1)))]
    exact congrArg Quotient.mk' (product f x 0 q p)

end HaefligerThurston.DerivativeLift

namespace PlainHaefliger
open scoped Topology
open HaefligerThurston DerivativeLift Geometric.OrthoBar
variable {n : ℕ}

/-- The map on cubical homotopy classes, including components. -/
def on_classes (x : BGamma n) (i : ℕ) :
    π_ i (BGamma n) x → π_ i (BGL n) (normal n x) :=
  classes (x:=x) ⟨normal n,normal_continuous n⟩ rfl i

theorem surjective (x : BGamma n) (i : ℕ) (hi : i ≤ 2*n+1) :
    Function.Surjective (on_classes x i) :=
  onto (f:=⟨normal n,normal_continuous n⟩) (derivative_disks n) hi x

theorem bijective (x : BGamma n) (i : ℕ) (hi : i ≤ 2*n) :
    Function.Bijective (on_classes x i) :=
  ⟨faithful (f:=⟨normal n,normal_continuous n⟩) (derivative_disks n) (Nat.succ_le_succ hi) x,
   surjective x i (by omega)⟩

/-- Composition is a group homomorphism in positive degrees. -/
def normal_map (x : BGamma n) (i : ℕ) :
    (π_ (i+1) (BGamma n) x) →* (π_ (i+1) (BGL n) (normal n x)) :=
  induced ⟨normal n,normal_continuous n⟩ x i

/-- The normal-bundle isomorphism in the connectivity range. -/
def normal_iso (x : BGamma n) (i : ℕ) (hi : i+1 ≤ 2*n) :
    (π_ (i+1) (BGamma n) x) ≃* (π_ (i+1) (BGL n) (normal n x)) :=
  MulEquiv.ofBijective (normal_map x i) (bijective x _ hi)

theorem onto_last (x : BGamma n) : Function.Surjective (normal_map x (2*n)) :=
  surjective x (2*n+1) le_rfl

#check bijective
#check normal_iso
#check onto_last
#print axioms DerivativeLift.onto
#print axioms DerivativeLift.faithful
#print axioms surjective
#print axioms bijective
#print axioms normal_map
#print axioms normal_iso
#print axioms onto_last

end PlainHaefliger
