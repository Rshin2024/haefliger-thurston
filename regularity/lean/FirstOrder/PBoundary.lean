import FirstOrder.PLayout

/-! Only the current column and its successor contribute to a boundary row. -/
namespace HTFirst.Horizontal
open FiniteOrderTools FiniteOrderTools.Assembly FiniteOrderTools.Refinement

theorem boundary_apply {T G V : Type} [AddCommGroup G] [AddCommGroup V]
    (D : Horizontal T) (L : Slots T G V) (H : D.Admissible L) {m : ℕ}
    (z : Rows T G) (b : Below m z) (j : ℕ) (hj : j ≤ m) :
    (D.layout L H).boundary m z j =
      D.hmap (j+1) (z (j+1)) + sign _ j (L.Q.d (z j)) := by
  rw [Layout.boundary, Finset.sum_apply]
  change (∑ r ∈ Finset.range (m+1), D.face L r (z r) j) = _
  simp only [face, Finset.sum_add_distrib]
  rw [add_comm]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [Finset.sum_eq_single (j+1)]
    · rw [ite_eq_left rfl]
    · intro r _ h
      exact ite_eq_right (Ne.symm h)
    · intro h
      simp only [Finset.mem_range] at h
      rw [ite_eq_left rfl, b (j+1) (by omega), map_zero]
  · rw [Finset.sum_eq_single j]
    · rw [ite_eq_left rfl]
    · intro r _ h
      exact ite_eq_right (Ne.symm h)
    · intro h
      exact (h (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).elim

end HTFirst.Horizontal
