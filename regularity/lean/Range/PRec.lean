import Range.PRead
import Range.PChild

/-! Recursion on the dimension of the last cell. -/
noncomputable section
namespace HTRange.Descent
variable {p B h q : ℕ} {S : System p B} {s : Shape p B} (A : Descent S)

def total : ℕ → {h : ℕ} → Walk s h → (S.D s).A →+ S.Y.A
  | 0, _, _ => 0
  | q+1, _, α =>
    if hq : α.last.dim = q+1 then
      A.read α + ∑ i : Fin (q+2), (-1 : ℤ)^i.val •
        ((total q (α.child S.hB hq i)).comp (faceLin (S.D s) q i))
    else 0

theorem total_succ (α : Walk s h) (hq : α.last.dim = q+1) (x : (S.D s).A) :
    A.total (q+1) α x =
      A.read α x + ∑ i : Fin (q+2), (-1 : ℤ)^i.val •
        A.total q (α.child S.hB hq i) (faceLin (S.D s) q i x) := by
  rw [total,dite_eq_left hq]
  simp only [AddMonoidHom.add_apply,AddMonoidHom.finsetSum_apply,
    AddMonoidHom.smul_apply,AddMonoidHom.comp_apply]

def op (t : Shape p B) : (S.D t).A →+ S.Y.A := A.total t.dim (Walk.start t)

end HTRange.Descent
