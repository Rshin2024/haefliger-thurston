import Range.PTerms
import Range.PCutChild

/-! The last front term at a child skips its parent. All earlier deletions
commute with the facet choice, giving the recursive terms of the old sides. -/
namespace HTRange.Descent
variable {p B h q : ℕ} {S : System p B} {s : Shape p B}

private theorem child_front (A : Descent S) (α : Walk s (h+1))
    (hq : α.last.dim = q+1) (i : Fin (q+2)) (y : (S.D s).A) :
    A.frontTerms q (α.child S.hB hq i) y =
      (∑ j : Fin (h+1), (-1 : ℤ)^j.val •
        A.total q ((α.child S.hB hq i).cut j.castSucc.castSucc) y) +
        (-1 : ℤ)^(h+1) • A.total q (α.jump S.hB hq i) y := by
  rw [A.frontTerms_succ, Fin.sum_univ_castSucc]
  rfl

theorem sum_sides (A : Descent S) (α : Walk s h) (hq : α.last.dim = q+1)
    (x : (S.D s).A) :
    A.sides α x + (∑ i : Fin (q+2), (-1 : ℤ)^i.val •
        A.frontTerms q (α.child S.hB hq i) (faceLin (S.D s) q i x)) =
      A.frontTerms (q+1) α x + (-1 : ℤ)^h • A.jumpTerms (q+1) α x := by
  rw [A.jumpTerms_succ α hq x]
  cases h with
  | zero =>
    simp [sides, frontTerms, Walk.jump]
  | succ h =>
    simp only [child_front, smul_add, Finset.sum_add_distrib, Finset.smul_sum]
    rw [← add_assoc]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [Finset.sum_comm, A.frontTerms_succ]
      simp only [sides, AddMonoidHom.finsetSum_apply, AddMonoidHom.smul_apply]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro j _
      have hc : (α.cut j.castSucc).last.dim = q+1 := by rw [α.cut_last j, hq]
      rw [A.total_succ _ hc, smul_add, Finset.smul_sum]
      refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl ?_)
      intro i _
      rw [α.cut_child S.hB hq i j hc, smul_comm]
    · exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

end HTRange.Descent
