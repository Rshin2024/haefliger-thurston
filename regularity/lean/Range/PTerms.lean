import Range.PRec

/-! Two kinds of terms after taking the differential of the descent operator. -/
noncomputable section
namespace HTRange.Descent
variable {p B h q : ℕ} {S : System p B} {s : Shape p B} (A : Descent S)

def frontTerms (q : ℕ) : {h : ℕ} → Walk s h → (S.D s).A →+ S.Y.A
  | 0, _ => 0
  | h+1, α => ∑ j : Fin (h+1), (-1 : ℤ)^j.val • A.total q (α.cut j.castSucc)

def jumpTerms : ℕ → Walk s h → (S.D s).A →+ S.Y.A
  | 0, _ => 0
  | q+1, α =>
    if hq : α.last.dim = q+1 then
      ∑ i : Fin (q+2), (-1 : ℤ)^i.val •
        ((A.total q (α.jump S.hB hq i)).comp (faceLin (S.D s) q i))
    else 0

theorem frontTerms_succ (q : ℕ) (α : Walk s (h+1)) (x : (S.D s).A) :
    A.frontTerms q α x =
      ∑ j : Fin (h+1), (-1 : ℤ)^j.val • A.total q (α.cut j.castSucc) x := by
  simp only [frontTerms, AddMonoidHom.finsetSum_apply, AddMonoidHom.smul_apply]

theorem jumpTerms_succ (α : Walk s h) (hq : α.last.dim = q+1) (x : (S.D s).A) :
    A.jumpTerms (q+1) α x =
      ∑ i : Fin (q+2), (-1 : ℤ)^i.val •
        A.total q (α.jump S.hB hq i) (faceLin (S.D s) q i x) := by
  rw [jumpTerms,dite_eq_left hq]
  simp only [AddMonoidHom.finsetSum_apply, AddMonoidHom.smul_apply,
    AddMonoidHom.comp_apply]

end HTRange.Descent
