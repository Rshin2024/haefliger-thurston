import PairedNet
import Mathlib.Data.Finset.Prod

/-! Descend the graph by the two vertex operations on the boundary.
An edge connects only one varying input at a time. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples.Paired
open Finsupp hiding some
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Tensor Relative
variable {G I J : Type} [Group G] {h : I → ℕ} {l : J → ℕ}
    {p q n m k r : ℕ} {X : Matrix (shape G) h} {Y : Matrix (shape G) l}
    {x : Col I G} {y : Col J G} {z : Col (I × J) G}

open Bridge

open Coords
open scoped Classical
variable {i : I} {v u : List G} {a b : G}

namespace Net
variable (U : Net G) (B : Finset (G × G))


def extras :=
  let f := fun t : G × G => t.1*t.2⁻¹
  let g := fun p : (G × G) × G => p.1.1*p.2*p.1.2⁻¹
  (U.points ×ˢ U.points).image f ∪ (B ×ˢ U.points).image g

lemma face_entry {x y : G} (t : x ∈ U.points) (g : y ∈ U.points) :
    x*y⁻¹ ∈ U.extras B :=
  Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(x,y),Finset.mem_product.mpr ⟨t,g⟩,rfl⟩)

lemma pair_entry {x y z : G} (t : (x,y) ∈ B) (g : z ∈ U.points) :
    x*z*y⁻¹ ∈ U.extras B :=
  Finset.mem_union_right _ (Finset.mem_image.mpr ⟨((x,y),z),Finset.mem_product.mpr ⟨t,g⟩,rfl⟩)

inductive Edge (U : Net G) (B : Finset (G × G)) : G → G → Prop
  | numerator {a b c : G} (e : U.pairs a b) (h : c ∈ U.points) : Edge U B (a*c⁻¹) (b*c⁻¹)
  | denominator {a b c : G} (e : U.pairs a b) (h : c ∈ U.points) : Edge U B (c*a⁻¹) (c*b⁻¹)
  | multiply {a b c d : G} (e : U.pairs a b) (h : (c,d) ∈ B) : Edge U B (c*a*d⁻¹) (c*b*d⁻¹)

def next : Net G where
  points := U.extras B
  unit := by simpa using U.face_entry B U.unit U.unit
  pairs := U.Edge B
  ends := by
    intro x y e
    cases e with
    | numerator e h =>
      exact ⟨U.face_entry B (U.ends e).1 h,U.face_entry B (U.ends e).2 h⟩
    | denominator e h =>
      exact ⟨U.face_entry B h (U.ends e).1,U.face_entry B h (U.ends e).2⟩
    | multiply e h =>
      exact ⟨U.pair_entry B h (U.ends e).1,U.pair_entry B h (U.ends e).2⟩

lemma next_size :
    (U.next B).points.card ≤ U.points.card*U.points.card + B.card*U.points.card := by
  dsimp only [next,extras]
  apply (Finset.card_union_le _ _).trans
  apply Nat.add_le_add
  · exact Finset.card_image_le.trans_eq (Finset.card_product _ _)
  · exact Finset.card_image_le.trans_eq (Finset.card_product _ _)

end Net
end HaefligerThurston.Wall.Tuples.Paired
