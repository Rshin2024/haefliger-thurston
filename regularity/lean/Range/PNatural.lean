import Range.PRec
import Range.PPre

/-! Naturality of the total operator under a change of source. -/
namespace HTRange.Descent
variable {p B h q : ℕ} {S : System p B} {s t : Shape p B} (A : Descent S)

/-- Precomposition of a walk pushes the source coefficient along its new arrow. -/
theorem total_pre (q : ℕ) (α : Walk s h) (f : Arrow t s) (x : (S.D t).A) :
    A.total q (α.pre f) x = A.total q α ((S.push f).linear x) := by
  induction q generalizing h x with
  | zero => simp only [total, AddMonoidHom.zero_apply]
  | succ q ih =>
    by_cases hq : α.last.dim = q+1
    · rw [A.total_succ (α.pre f) hq, A.total_succ α hq]
      refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl ?_)
      · change A.U α.toFlag ((S.push (f.trans (α.via 0))).linear x) =
          A.U α.toFlag ((S.push (α.via 0)).linear ((S.push f).linear x))
        rw [S.push_comp]
      · intro i _
        rw [α.child_pre S.hB hq i f, ih, faceLin_map]
    · have hq' : (α.pre f).last.dim ≠ q+1 := hq
      rw [total, dite_eq_right hq', total, dite_eq_right hq]
      rfl

/-- On a Moore input all positive-length flag terms vanish. -/
theorem op_moore (t : Cell p B (q+1)) {x : (S.D t.val).A}
    (hz : ∀ i : Fin (q+2), faceLin (S.D t.val) q i x = 0) :
    A.op t.val x = A.U (Flag.point t.val) x := by
  have point : A.read (Walk.start t.val) x = A.U (Flag.point t.val) x := by
    change A.U (Flag.point t.val) ((S.push (Arrow.id t.val)).linear x) = _
    rw [S.push_id]
  rw [op, t.property, A.total_succ (Walk.start t.val) t.property]
  simp only [hz, map_zero, smul_zero, Finset.sum_const_zero, add_zero, point]

/-- Jumping from a point to one of its facets gives the facet operator. -/
theorem total_jump (t : Cell p B (q+1)) (i : Fin (q+2)) (x : (S.D t.val).A) :
    A.total q ((Walk.start t.val).jump S.hB t.property i) x =
      A.op (t.facet S.hB i).val ((S.push (t.facetArrow S.hB i)).linear x) := by
  rw [Walk.start_jump]
  exact A.total_pre q (Walk.start (t.facet S.hB i).val) (t.facetArrow S.hB i) x

end HTRange.Descent
