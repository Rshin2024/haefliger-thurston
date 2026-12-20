import Range.TCell
import Range.TSelect

/-! # Deleting a vertex of a fixed-dimensional cell -/

noncomputable section
namespace HTRange.Cell

variable {p B k : ℕ} (s : Cell p B (k+1)) (hB : 0 < B) (i : Fin (k+2))

/-- The embedding of positions omitting the specified vertex. -/
def facetPos : Fin (k+1) ↪o Fin (s.val.dim+1) :=
  i.succAboveOrderEmb.trans
    (Fin.castOrderIso (congrArg Nat.succ s.property.symm)).toOrderEmbedding

@[simp] theorem facetPos_apply (v : Fin (k+1)) :
    s.facetPos i v = Fin.cast (congrArg Nat.succ s.property.symm) (i.succAbove v) := rfl

/-- Normalize the remaining tuple, keeping its dimension in the type. -/
def facet : Cell p B k :=
  ⟨s.val.select hB (s.facetPos i), rfl⟩

/-- The arrow records the selected positions and the anchor of the remaining tuple. -/
def facetArrow : Arrow s.val (s.facet hB i).val :=
  s.val.selectArrow hB (s.facetPos i)

@[simp] theorem facet_V (v : Fin (k+1)) :
    (s.facet hB i).V v = normalize B (s.V ∘ i.succAbove) v := rfl

theorem facet_vertices :
    (s.facet hB i).V = normalize B (s.V ∘ i.succAbove) := rfl

@[simp] theorem facetArrow_w :
    (s.facetArrow hB i).w = anchor B (s.V ∘ i.succAbove) := rfl

@[simp] theorem facetArrow_pos (v : Fin (k+1)) :
    (s.facetArrow hB i).pos v =
      Fin.cast (congrArg Nat.succ s.property.symm) (i.succAbove v) := rfl

theorem facetArrow_eqn (v : Fin (k+1)) :
    s.V (i.succAbove v) = join B (s.facetArrow hB i).w ((s.facet hB i).V v) :=
  (s.facetArrow hB i).eqn v

end HTRange.Cell
