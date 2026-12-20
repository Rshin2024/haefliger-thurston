import TransportCore.PlaceComplexMap

namespace HTRange

/-- Deleting two faces in opposite orders gives equal terms with opposite signs. -/
theorem double_face_sum {A : Type} [AddCommGroup A] {k : ℕ}
    (f : Fin (k+2) → Fin (k+1) → A)
    (hf : ∀ i j : Fin (k+1), i ≤ j → f j.succ i = f i.castSucc j) :
    (∑ i : Fin (k+2), (-1 : ℤ)^i.val • ∑ j : Fin (k+1), (-1 : ℤ)^j.val • f i j) = 0 := by
  let F (i : Fin (k+2)) (j : Fin (k+1)) := (-1 : ℤ)^i.val • (-1 : ℤ)^j.val • f i j
  have split (j : Fin (k+1)) : (∑ i, F i j) =
      (∑ i : Fin (k+1), if i ≤ j then F i.castSucc j else 0) +
      (∑ i : Fin (k+1), if j ≤ i then F i.succ j else 0) := by
    calc
      (∑ i, F i j) =
          (∑ i, if i.val ≤ j.val then F i j else 0) +
          (∑ i, if j.val < i.val then F i j else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rcases le_or_gt i.val j.val with h | h
        · simp [h, not_lt.mpr h]
        · simp [h, not_le.mpr h]
      _ = _ := by
        rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ (f := fun i : Fin (k+2) =>
          if j.val < i.val then F i j else 0)]
        simp [not_le.mpr j.isLt]
  simp only [Finset.smul_sum]
  change (∑ i, ∑ j, F i j) = 0
  rw [Finset.sum_comm]
  simp_rw [split]
  rw [Finset.sum_add_distrib, Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases h : i ≤ j
  · simp [h, F, hf i j h, pow_succ, smul_comm ((-1 : ℤ)^j.val) ((-1 : ℤ)^i.val)]
  · simp [h]

end HTRange
