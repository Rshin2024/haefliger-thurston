import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic

/-! Coordinate insertion and cancellation of opposite orders. -/

namespace HTRange.S

/-- Inserting at a smaller coordinate before or after a larger one. -/
theorem insert_swap {p : ℕ} {X : Type} (i j : Fin (p+1)) (h : i ≤ j)
    (a b : X) (x : Fin p → X) :
    (Fin.insertNth i.castSucc a (Fin.insertNth j b x) : Fin (p+2) → X) =
      Fin.insertNth j.succ b (Fin.insertNth i a x) := by
  refine Fin.insertNth_eq_iff.mpr ⟨?_, Fin.insertNth_eq_iff.mpr ⟨?_, ?_⟩⟩
  · rw [← Fin.succAbove_succ_of_le j i h, Fin.insertNth_apply_succAbove,
      Fin.insertNth_apply_same]
  · rw [Fin.removeNth_apply, Fin.succAbove_castSucc_of_le i j h, Fin.insertNth_apply_same]
  · rw [Fin.removeNth_removeNth_eq_swap, Fin.predAbove_castSucc_of_le j i h,
      Fin.succAbove_castSucc_of_le i j h, Fin.removeNth_insertNth, Fin.removeNth_insertNth]

/-- Cancel the first row against the first column, then shift both indices. -/
theorem side_sum_cancel {M : Type} [AddCommGroup M] {n : ℕ}
    (f : Fin (n+1) → Fin n → M)
    (h : ∀ i j : Fin n, i ≤ j → f i.castSucc j + f j.succ i = 0) :
    ∑ i, ∑ j, f i j = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have row (i : Fin (n+1)) :
        (∑ j, f i.succ j) = f i.succ 0 + ∑ j : Fin n, f i.succ j.succ :=
      Fin.sum_univ_succ _
    rw [Fin.sum_univ_succ]
    simp_rw [row]
    rw [Finset.sum_add_distrib, ← add_assoc, ← Finset.sum_add_distrib]
    have first (j : Fin (n+1)) (_ : j ∈ Finset.univ) :
        f 0 j + f j.succ 0 = 0 := h 0 j (Fin.zero_le j)
    rw [Finset.sum_eq_zero first, zero_add]
    refine ih (fun i j => f i.succ j.succ) ?_
    intro i j hij
    simpa only [Fin.succ_castSucc] using h i.succ j.succ (Fin.succ_le_succ_iff.mpr hij)

end HTRange.S
