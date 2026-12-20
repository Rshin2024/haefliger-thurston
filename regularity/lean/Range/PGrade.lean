import Range.PRec
import Range.PVertical

/-! Recursive flag evaluation preserves total degree and kills mixed inputs
through degree p when the walk starts with the identity arrow. -/
namespace HTRange.Descent

variable {p B h q : ℕ} {S : System p B} {s : Shape p B}

private theorem total_grade (A : Descent S) (α : Walk s h) (hq : α.last.dim = q)
    {x : (S.D s).A} (hx : x ∈ (S.D s).grade q) :
    A.total q α x ∈ S.Y.grade (q+h) := by
  induction q generalizing h x with
  | zero =>
    rw [total]
    exact AddSubgroup.zero_mem _
  | succ q ih =>
    rw [A.total_succ α hq]
    have bound : q+1+h ≤ p+1 := by rw [← hq]; exact α.toFlag.last_add_le
    refine AddSubgroup.add_mem _ (A.read_grade α (Nat.succ_pos q) bound hx) ?_
    refine AddSubgroup.sum_mem _ fun i _ => AddSubgroup.zsmul_mem _ ?_ _
    rw [show q+1+h = q+(h+1) by omega]
    exact ih _ (α.child_dim S.hB hq i) (faceLin_grade i hx)

/-- The operator on a cell has values in the target grade of that cell. -/
theorem op_grade (A : Descent S) (t : Shape p B) {x : (S.D t).A}
    (hx : x ∈ (S.D t).grade t.dim) : A.op t x ∈ S.Y.grade t.dim :=
  A.total_grade (Walk.start t) rfl hx

private theorem push_mixed {t : Shape p B} (e : t = s) (f : Arrow s t)
    (ef : HEq f (Arrow.id s)) {x : (S.D s).A} (hm : x ∈ S.mixed s) :
    (S.push f).linear x ∈ S.mixed t := by
  subst t
  rw [eq_of_heq ef, S.push_id]
  exact hm

private theorem total_vanish (A : Descent S) (α : Walk s h) (hq : α.last.dim = q)
    (bound : q+h ≤ p) (start : α.first = s ∧ HEq (α.via 0) (Arrow.id s))
    {x : (S.D s).A} (hx : x ∈ (S.D s).grade q) (hm : x ∈ S.mixed s) :
    A.total q α x = 0 := by
  induction q generalizing h x with
  | zero => rw [total, AddMonoidHom.zero_apply]
  | succ q ih =>
    have hr : A.read α x = 0 :=
      A.vanish α.toFlag (Nat.succ_pos q) bound ((S.push (α.via 0)).grade hx)
        (push_mixed start.1 (α.via 0) start.2 hm)
    rw [A.total_succ α hq, hr, zero_add]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hs : (α.child S.hB hq i).first = s ∧
        HEq ((α.child S.hB hq i).via 0) (Arrow.id s) := by
      unfold Walk.child
      exact ⟨(α.snoc_obj_castSucc _ _ (0 : Fin (h+1))).trans start.1,
        (α.snoc_via_castSucc _ _ (0 : Fin (h+1))).trans start.2⟩
    rw [ih _ (α.child_dim S.hB hq i) (by omega) hs
      (faceLin_grade i hx) (S.mixed_face i hx hm), smul_zero]

/-- Mixed chains have zero recursive evaluation through degree p. -/
theorem op_vanish (A : Descent S) (t : Shape p B) (ht : t.dim ≤ p)
    {x : (S.D t).A} (hx : x ∈ (S.D t).grade t.dim) (hm : x ∈ S.mixed t) :
    A.op t x = 0 :=
  A.total_vanish (Walk.start t) rfl ht ⟨rfl, HEq.rfl⟩ hx hm

end HTRange.Descent
