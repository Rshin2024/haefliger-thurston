import Range.PChild
import Range.PShortcut

/-! The two orders of deleting vertices give the same walk after
the intermediate cell has been removed. -/
namespace HTRange.Walk

variable {p B h k : ℕ} {s : Shape p B}

/-- View the last cell through a supplied identification, retaining the
actual facet arrow as a heterogeneous equality. -/
private theorem child_snoc_at (α : Walk s h) (b : 0 < B) (hq : α.last.dim = k+1)
    (y : Cell p B (k+1)) (hy : α.last = y.val) (i : Fin (k+2)) :
    ∃ g : Arrow α.last (y.facet b i).val, HEq g (y.facetArrow b i) ∧
      α.child b hq i = α.snoc g (show k < α.last.dim by omega) := by
  have e : y = (⟨α.last, hq⟩ : Cell p B (k+1)) := Subtype.ext hy.symm
  subst y
  exact ⟨_, HEq.rfl, rfl⟩

/-- Jumping from a child appends the composite of its two facet arrows. -/
private theorem child_jump_eq (α : Walk s h) (b : 0 < B) (hq : α.last.dim = k+2)
    (j : Fin (k+3)) (i : Fin (k+2)) :
    (α.child b hq j).jump b (α.child_dim b hq j) i =
      α.snoc ((Cell.facetArrow (⟨α.last, hq⟩ : Cell p B (k+2)) b j).trans
        ((Cell.facet (⟨α.last, hq⟩ : Cell p B (k+2)) b j).facetArrow b i))
        (show k < α.last.dim by omega) := by
  let x : Cell p B (k+2) := ⟨α.last, hq⟩
  have hd := α.child_dim b hq j
  obtain ⟨g, eg, e⟩ := child_snoc_at (α.child b hq j) b hd
    (x.facet b j) (α.child_last b hq j) i
  unfold jump
  rw [e]
  exact α.shortcut (x.facetArrow b j) (show k+1 < α.last.dim by omega)
    g (show k < (α.child b hq j).last.dim by omega)
    ((x.facet b j).facetArrow b i) eg (show k < α.last.dim by omega)

theorem child_pair (α : Walk s h) (b : 0 < B) (hq : α.last.dim = k+2)
    (i j : Fin (k+2)) (e : i ≤ j) :
    (α.child b hq j.succ).jump b (α.child_dim b hq j.succ) i =
      (α.child b hq i.castSucc).jump b (α.child_dim b hq i.castSucc) j := by
  let x : Cell p B (k+2) := ⟨α.last, hq⟩
  rw [child_jump_eq, child_jump_eq]
  apply α.snoc_congr
  · exact congrArg Subtype.val (x.facet_facet b i j e)
  · exact x.facetArrow_facetArrow b i j e

end HTRange.Walk
