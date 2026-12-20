import Range.PTerms
import Range.PFacePair
import Range.PDouble
import Range.PChildPair

/-! Double descents cancel after omitting the intermediate cell. -/
namespace HTRange.Descent

variable {p B h q : ℕ} {S : System p B} {s : Shape p B}

theorem sum_jump (A : Descent S) (α : Walk s h) (hq : α.last.dim = q+1)
    {x : (S.D s).A} (hx : x ∈ (S.D s).grade (q+1)) :
    (∑ i : Fin (q+2), (-1 : ℤ)^i.val •
      A.jumpTerms q (α.child S.hB hq i) (faceLin (S.D s) q i x)) = 0 := by
  cases q with
  | zero => simp [jumpTerms]
  | succ k =>
    let F (i : Fin (k+3)) (j : Fin (k+2)) :=
      A.total k ((α.child S.hB hq i).jump S.hB (α.child_dim S.hB hq i) j)
        (faceLin (S.D s) k j (faceLin (S.D s) (k+1) i x))
    calc
      _ = ∑ i : Fin (k+3), (-1 : ℤ)^i.val •
          ∑ j : Fin (k+2), (-1 : ℤ)^j.val • F i j := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [A.jumpTerms_succ _ (α.child_dim S.hB hq i)]
      _ = 0 := by
        apply double_face_sum (k := k+1) F
        intro i j e
        unfold F
        rw [α.child_pair S.hB hq i j e, faceLin_faceLin i j e hx]

end HTRange.Descent
