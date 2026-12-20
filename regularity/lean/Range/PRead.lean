import Range.PDescent
import Range.PChain

/-! A flag operator with a fixed initial coefficient complex. -/
noncomputable section
namespace HTRange.Descent
variable {p B h : ℕ} {S : System p B} {s : Shape p B} (A : Descent S)

def read (α : Walk s h) : (S.D s).A →+ S.Y.A :=
  (A.U α.toFlag).comp (S.push (α.via 0)).linear

def sides : {h : ℕ} → Walk s h → (S.D s).A →+ S.Y.A
  | 0, _ => 0
  | h+1, α => ∑ j : Fin (h+1), (-1 : ℤ)^j.val • A.read (α.cut j.castSucc)

def tail : {h : ℕ} → Walk s h → (S.D s).A →+ S.Y.A
  | 0, _ => 0
  | h+1, α => A.read (α.cut (Fin.last (h+1)))

end HTRange.Descent
