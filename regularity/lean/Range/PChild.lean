import Range.PAppend

/-! Append one facet of the last object, or pass straight to that facet
by deleting the old last object. -/
noncomputable section
namespace HTRange.Walk
variable {p B h q : ℕ} {s : Shape p B}

def child (α : Walk s h) (b : 0 < B) (hq : α.last.dim = q+1) (i : Fin (q+2)) :
    Walk s (h+1) :=
  α.snoc (Cell.facetArrow (⟨α.last,hq⟩ : Cell p B (q+1)) b i)
    (show q < α.last.dim by omega)

theorem child_last (α : Walk s h) (b : 0 < B) (hq : α.last.dim = q+1) (i : Fin (q+2)) :
    (α.child b hq i).last = (Cell.facet (⟨α.last,hq⟩ : Cell p B (q+1)) b i).val :=
  α.snoc_last _ _

theorem child_dim (α : Walk s h) (b : 0 < B) (hq : α.last.dim = q+1) (i : Fin (q+2)) :
    (α.child b hq i).last.dim = q := by rw [child_last]; rfl

def jump (α : Walk s h) (b : 0 < B) (hq : α.last.dim = q+1) (i : Fin (q+2)) :
    Walk s h := (α.child b hq i).cut (Fin.last h).castSucc

end HTRange.Walk
