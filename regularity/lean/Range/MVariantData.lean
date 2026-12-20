import Range.MBase

/-! Finite lists of representatives of a common exterior class. -/
noncomputable section
namespace HTRange
open FiniteTransport

/-- Add a block of length a at the label none. -/
def Marks.plus (M : Marks) (a : ℕ) : Marks where
  B := Option M.B
  fin := inferInstance
  len
    | none => a
    | some i => M.len i

structure NObj (n r : ℕ) (M : Marks) (U : Set (E n)) (a k : ℕ) where
  tip : ZObj n r M U k
  row : Fin a → YObj n r M U k
  over : ∀ i, (row i).cls = tip

variable {n r a k : ℕ} {M : Marks} {U : Set (E n)}

@[ext] theorem NObj.ext {x y : NObj n r M U a k} (ht : x.tip = y.tip)
    (hr : ∀ i, x.row i = y.row i) : x = y := by
  cases x
  cases y
  cases ht
  cases funext hr
  rfl

theorem NObj.same (x : NObj n r M U a k) (i j : Fin a) :
    (x.row i).Same (x.row j) :=
  YObj.cls_eq.mp ((x.over i).trans (x.over j).symm)

def nBase (n r : ℕ) (M : Marks) (U : Set (E n)) (a k : ℕ) : NObj n r M U a k where
  tip := zBase n r M U k
  row _ := yBase n r M U k
  over _ := rfl

theorem NObj.vertex (x : NObj n r M U a 0) : x = nBase n r M U a 0 :=
  NObj.ext x.tip.vertex fun i => (x.row i).vertex

end HTRange
