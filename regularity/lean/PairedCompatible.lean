import PairedNetNext

/-! Compatibility of the finite graphs with every face and shuffle
in the given differential, including the last face. -/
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


structure Contains (X : Matrix (shape G) h) (T : Set I) (B : Finset (G × G)) : Prop where
  closed : ∀ i ∈ T, ∀ t ∈ (pack (X.row i)).support, t.1 ∈ T
  pairs : ∀ i ∈ T, ∀ t ∈ (pack (X.row i)).support,
    ∀ a ∈ t.2.val, ∀ b ∈ t.2.val, (a,b) ∈ B

lemma vertex_face (x y : G) (a : x ∈ U.points) (b : y ∈ U.points) :
    (U.next B).choose (x*y⁻¹) = (U.next B).choose (U.choose x*(U.choose y)⁻¹) :=
  (U.travel (V:=U.next B) (fun z => z*y⁻¹) (fun _ _ h => Edge.numerator h b) x).trans
    (U.travel (V:=U.next B) (fun z => U.choose x*z⁻¹)
      (fun _ _ h => Edge.denominator h (U.inside _ a)) y)

lemma vertex_product (x y z : G) (a : (x,y) ∈ B) :
    (U.next B).choose (x*z*y⁻¹) = (U.next B).choose (x*U.choose z*y⁻¹) :=
  U.travel (V:=U.next B) (fun w => x*w*y⁻¹) (fun _ _ h => Edge.multiply h a) z

theorem compatible {T : Set I} (d : Contains X T B) :
    Step X (U.paint T) ((U.next B).paint T) where
  old := Set.Subset.rfl
  face x hx y hy := ⟨U.face_entry B hx hy,
    U.face_entry B (U.inside _ hx) (U.inside _ hy),U.vertex_face B x y hx hy⟩
  row i hi t ht := by
    refine ⟨d.closed i hi t ht,?_⟩
    intro a ha b hb x hx
    have e := d.pairs i hi t ht a ha b hb
    exact ⟨U.pair_entry B e hx,U.pair_entry B e (U.inside _ hx),U.vertex_product B a b x e⟩

end Net
end HaefligerThurston.Wall.Tuples.Paired
