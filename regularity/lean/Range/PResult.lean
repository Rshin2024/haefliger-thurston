import Range.PStep
import Range.PGrade
import Range.PNatural

/-! From the boundary relation on flags to the signed facet sum.
The singleton flag gives the desired operator on the whole model. -/
namespace HTRange.Descent
variable {p B q : ℕ} {S : System p B}

theorem op_d (A : Descent S) (t : Cell p B (q+1)) {x : (S.D t.val).A}
    (hx : x ∈ (S.D t.val).grade (q+1)) :
    S.Y.d (A.op t.val x) =
      ∑ i : Fin (q+2), (-1:ℤ)^i.val • A.op (t.facet S.hB i).val
        ((S.push (t.facetArrow S.hB i)).linear (faceLin (S.D t.val) q i x)) := by
  rw [op,t.property,A.identity (q+1) (Walk.start t.val) t.property hx,
      A.jumpTerms_succ (Walk.start t.val) t.property]
  simp only [frontTerms,tail,AddMonoidHom.zero_apply,pow_zero,one_smul,zero_add]
  exact Finset.sum_congr rfl fun i _ =>
    congrArg ((-1:ℤ)^i.val • ·) (A.total_jump t i (faceLin (S.D t.val) q i x))

end HTRange.Descent
