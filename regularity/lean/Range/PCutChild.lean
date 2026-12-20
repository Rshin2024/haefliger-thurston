import Range.PCut
import Range.PChild

/-! Deleting an earlier vertex preserves the final facet extension. -/
namespace HTRange.Walk
variable {p B : ℕ}

private theorem child_at_cell {s : Shape p B} {h q : ℕ} (α : Walk s h)
    (b : 0 < B) (hq : α.last.dim = q+1) (x : Cell p B (q+1)) (e : α.last = x.val)
    (i : Fin (q+2)) :
    ∃ g : Arrow α.last (x.facet b i).val, HEq (x.facetArrow b i) g ∧
      α.child b hq i = α.snoc g (show q < α.last.dim by omega) := by
  have hx : x = (⟨α.last, hq⟩ : Cell p B (q+1)) := Subtype.ext e.symm
  subst x
  exact ⟨_, HEq.rfl, rfl⟩

theorem cut_child {s : Shape p B} {h q : ℕ} (α : Walk s (h+1))
    (b : 0 < B) (hq : α.last.dim = q+1) (i : Fin (q+2)) (j : Fin (h+1))
    (hc : (α.cut j.castSucc).last.dim = q+1) :
    (α.child b hq i).cut j.castSucc.castSucc = (α.cut j.castSucc).child b hc i := by
  let x : Cell p B (q+1) := ⟨α.last, hq⟩
  obtain ⟨g, he, e⟩ := child_at_cell (α.cut j.castSucc) b hc x (α.cut_last j) i
  rw [e]
  exact α.cut_snoc (x.facetArrow b i) (show q < α.last.dim by omega) j g
    (show q < (α.cut j.castSucc).last.dim by omega) he

end HTRange.Walk
