import Range.SHit
import Range.TFacet

/-! The image of a facet arrow detects exactly the corresponding translated word. -/
noncomputable section
namespace HTRange.S

variable {p B : ℕ}

/-- Deleting before or after translating gives the same word when the target
address is shifted by the anchor of the surviving vertices. -/
theorem hit_facet {k : ℕ} (s : Cell p B (k+1)) (hB : 0 < B) (i : Fin (k+2))
    (x : Addr p) :
    Hit B s.V i (fun j => join B ((s.facetArrow hB i).map x) ((s.facet hB i).V j)) x := by
  unfold Hit
  funext j
  rw [s.facetArrow_eqn hB i j, Arrow.map, join_assoc]

/-- At a specified deletion index, equality of translated tuples determines both
the normalized target cell and its slot. -/
theorem hit_iff_facet (s : Cell p B (p+1)) (t : Cell p B p) (hB : 0 < B)
    (i : Fin (p+2)) (a : Addr p) :
    (∃ x ∈ s.val.slots, Hit B s.V i (fun j => join B a (t.V j)) x) ↔
      s.facet hB i = t ∧ a ∈ (s.facetArrow hB i).map '' s.val.slots := by
  constructor
  · rintro ⟨x,hx,h⟩
    have he := (hit_facet s hB i x).symm.trans h
    have ha := congrArg (anchor B) he
    rw [anchor_join hB, anchor_join hB, Cell.normal, Cell.normal, join_zero, join_zero] at ha
    refine ⟨Cell.V_injective ?_, x, hx, ha⟩
    rw [ha] at he
    funext j
    exact join_left_cancel B a (congrFun he j)
  · rintro ⟨rfl,x,hx,rfl⟩
    exact ⟨x,hx,hit_facet s hB i x⟩

end HTRange.S
