import GermStringsLaws
import GermStringsLow
import GermFiber

/-!
# Pointed homeomorphism of the framed fibers

We use the same path interval and the compact-open topology throughout.
The source and target of the derivative map now use only adjacent arrows.
-/

noncomputable section
namespace HaefligerThurston.Geometric
open scoped Topology
namespace Nerve

variable {k m : ℕ}

open scoped unitInterval

section Comparison

variable {A B A' B' : Type}
  [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace A'] [TopologicalSpace B']

/-- A strictly commuting square with horizontal homeomorphisms
induces a homeomorphism of the path models of the two fibers. -/
def fiberCongr {p : C(A,B)} {p' : C(A',B')} {b : B} {b' : B'}
    (u : A ≃ₜ A') (v : B ≃ₜ B') (h : ∀ a, v (p a) = p' (u a)) (e : v b = b') :
    HomotopyFiber p b ≃ₜ HomotopyFiber p' b' := by
  refine (u.prodCongr ((Homeomorph.refl I).arrowCongr v)).subtype ?_
  intro z
  change z.2 0 = p z.1 ∧ z.2 1 = b ↔ v (z.2 0) = p' (u z.1) ∧ v (z.2 1) = b'
  rw [←h,←e,v.injective.eq_iff,v.injective.eq_iff]

end Comparison

abbrev GermSpace (n : ℕ) := (composable (Model n)).Space
abbrev LinearSpace (n : ℕ) := (powers (Geometric.GL (Model n))).Space

def adjacentBundle (n : ℕ) : C(GermSpace n,LinearSpace n) :=
  (adjacentNormal (Model n)).realize

def zeroPath (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Paths E 0 :=
  ⟨(fun _ => 0,Fin.elim0), fun i => Fin.elim0 i⟩

def adjacentOrigin (n : ℕ) : GermSpace n :=
  (composable (Model n)).point (zeroPath (Model n))

def adjacentVertex (n : ℕ) : LinearSpace n :=
  (powers (Geometric.GL (Model n))).point (fun _ => 1)

lemma origin_eq (n : ℕ) : germRealization (Model n) (origin n) = adjacentOrigin n := by
  have h : edges (atVertex (0 : Model n) 0) = zeroPath (Model n) :=
    Subtype.ext (Prod.ext rfl (funext fun i => Fin.elim0 i))
  exact congrArg (composable (Model n)).point h

lemma vertex_eq (n : ℕ) :
    groupRealization (Geometric.GL (Model n)) (vertex n) = adjacentVertex n := rfl

lemma bundle_square (n : ℕ) (z : BGamma n) :
    groupRealization (Geometric.GL (Model n)) (normalBundle n z) =
      adjacentBundle n (germRealization (Model n) z) :=
  normal_realization z

lemma adjacent_base (n : ℕ) : adjacentBundle n (adjacentOrigin n) = adjacentVertex n := by
  rw [←origin_eq,←bundle_square,normal_origin,vertex_eq]

abbrev AdjacentFramed (n : ℕ) := HomotopyFiber (adjacentBundle n) (adjacentVertex n)

def adjacentBasepoint (n : ℕ) : AdjacentFramed n :=
  ⟨(adjacentOrigin n,ContinuousMap.const _ (adjacentVertex n)),(adjacent_base n).symm,rfl⟩

def fiberHomeo (n : ℕ) : Framed n ≃ₜ AdjacentFramed n :=
  fiberCongr (germRealization (Model n)) (groupRealization (Geometric.GL (Model n)))
    (bundle_square n) (vertex_eq n)

lemma fiber_point (n : ℕ) (z : Framed n) :
    (fiberHomeo n z).val.1 = germRealization (Model n) z.val.1 := rfl

lemma fiber_path (n : ℕ) (z : Framed n) (r : I) :
    (fiberHomeo n z).val.2 r =
      groupRealization (Geometric.GL (Model n)) (z.val.2 r) := rfl

theorem fiber_basepoint (n : ℕ) :
    fiberHomeo n (basepoint n) = adjacentBasepoint n :=
  Subtype.ext (Prod.ext (origin_eq n) (ContinuousMap.ext fun _ => vertex_eq n))

end Nerve
end HaefligerThurston.Geometric
