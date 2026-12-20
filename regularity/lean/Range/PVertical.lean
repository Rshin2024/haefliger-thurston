import Range.PRead

/-! Grade and boundary of a flag operator read from a fixed source. -/
namespace HTRange.Descent
variable {p B h : ℕ} {S : System p B} {s : Shape p B}

theorem read_grade (A : Descent S) (α : Walk s h) {m : ℕ} {x : (S.D s).A}
    (hm : 0 < m) (hb : m+h ≤ p+1) (hx : x ∈ (S.D s).grade m) :
    A.read α x ∈ S.Y.grade (m+h) :=
  A.grade α.toFlag hm hb ((S.push (α.via 0)).grade hx)

private theorem read_cut (A : Descent S) (α : Walk s (h+1)) (j : Fin (h+2)) (x : (S.D s).A) :
    A.U (α.toFlag.face j)
      ((S.push (α.toFlag.front j)).linear ((S.push (α.via 0)).linear x)) =
    A.read (α.cut j) x := by
  have e : (α.via 0).trans (α.toFlag.front j) = (α.cut j).via 0 :=
    α.commute 0 (j.succAbove 0) (Fin.zero_le _)
  rw [← S.push_comp, e]
  rfl

/-- Separate the last face from the other flag faces and the vertical differential. -/
theorem d_read (A : Descent S) (α : Walk s h) {m : ℕ} {x : (S.D s).A}
    (hm : 0 < m) (hb : m+h ≤ p+1) (hx : x ∈ (S.D s).grade m) :
    S.Y.d (A.read α x) = A.sides α x + (-1:ℤ)^h • A.tail α x +
      (-1:ℤ)^h • A.read α ((S.D s).d x) := by
  cases h with
  | zero =>
    simp only [sides, tail, AddMonoidHom.zero_apply, smul_zero, zero_add, pow_zero, one_smul]
    exact (A.d_point α.toFlag hm hb ((S.push (α.via 0)).grade hx)).trans
      (congrArg (A.U α.toFlag) ((S.push (α.via 0)).commute x))
  | succ h =>
    change S.Y.d (A.U α.toFlag ((S.push (α.via 0)).linear x)) = _
    rw [A.d_flag α.toFlag hm hb ((S.push (α.via 0)).grade hx), (S.push (α.via 0)).commute x]
    simp only [read_cut A α]
    rw [Fin.sum_univ_castSucc]
    simp only [sides, tail, AddMonoidHom.finsetSum_apply, AddMonoidHom.smul_apply,
      Fin.val_castSucc, Fin.val_last]
    rfl

end HTRange.Descent
