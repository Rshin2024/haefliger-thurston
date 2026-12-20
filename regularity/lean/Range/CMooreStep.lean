import Range.CFace
import Range.CMooreIndex

/-! Boundary of one repeated vertex, evaluated on cycles with earlier faces zero. -/
noncomputable section
namespace HTRange.MooreStep
open FiniteOrderTools.Placement.Linear

variable {M : Model} {k : ℕ}

theorem pull_miss {z : M.C (k+1)} {i : Fin (k+2)} (h : faceCFinsupp M i z = 0)
    {p : ℕ} {u : Fin (p+1) → Fin (k+2)} (miss : ∀ x, u x ≠ i) :
    pullLin M u z = 0 := by
  choose v hv using fun x => Fin.exists_succAbove_eq (miss x)
  have he : u = i.succAbove ∘ v := (funext hv).symm
  change pullLin M i.succAbove z = 0 at h
  rw [he, ← pullLin_comp, h, map_zero]

theorem repeat_boundary (i : Fin (k+1)) (z : M.C (k+1)) (hz : M.bd k z = 0)
    (early : ∀ j : Fin (k+2), j < i.castSucc → faceCFinsupp M j z = 0) :
    M.bd (k+1) (pullLin M i.castSucc.predAbove z) =
      (-1 : ℤ)^i.val • pullLin M i.predAbove (faceCFinsupp M i.castSucc z) := by
  let A (j : Fin (k+3)) : M.C (k+1) :=
    (-1 : ℤ)^j.val • faceCFinsupp M j (pullLin M i.castSucc.predAbove z)
  let B (j : Fin (k+2)) : M.C (k+1) :=
    (-1 : ℤ)^j.val • pullLin M i.predAbove (faceCFinsupp M j z)
  have sumB : ∑ j, B j = 0 := by
    have h := congrArg (pullLin M i.predAbove) hz
    rw [bd_eq_sum_faceCFinsupp, map_sum, map_zero] at h
    simpa only [B, map_zsmul] using h
  have cancel : A i.castSucc.castSucc + A i.castSucc.succ = 0 := by
    unfold A faceCFinsupp
    rw [pullLin_comp, skip_dup, pullLin_comp, skip_dup_next, Fin.val_castSucc, Fin.val_succ,
        pow_succ, mul_neg_one, neg_smul, add_neg_cancel]
  have tail : ∀ j : Fin (k+2), j ≠ i.castSucc →
      A (i.castSucc.castSucc.succAbove j) + B j = 0 := by
    intro j hj
    rcases lt_or_gt_of_ne hj with h | h
    · rw [Fin.succAbove_castSucc_of_lt _ _ h]
      unfold A B
      rw [early j h, map_zero, smul_zero, add_zero]
      unfold faceCFinsupp
      rw [pullLin_comp, pull_miss (early j h) (early_drop i j h), smul_zero]
    · rw [Fin.succAbove_castSucc_of_le _ _ h.le]
      unfold A B faceCFinsupp
      rw [pullLin_comp, late_drop i j h, pullLin_comp, Fin.val_succ, pow_succ,
          mul_neg_one, neg_smul, neg_add_cancel]
  calc
    _ = (∑ j, A j) + ∑ j, B j := by
      rw [sumB, add_zero]
      exact bd_eq_sum_faceCFinsupp _
    _ = A i.castSucc.castSucc +
        ∑ j, (A (i.castSucc.castSucc.succAbove j) + B j) := by
      rw [Fin.sum_univ_succAbove A i.castSucc.castSucc, add_assoc, Finset.sum_add_distrib]
    _ = B i.castSucc := by
      rw [Finset.sum_eq_single_of_mem i.castSucc (Finset.mem_univ _)
        (fun j _ hj => tail j hj), Fin.succAbove_castSucc_self, ← add_assoc, cancel, zero_add]
    _ = _ := rfl

theorem erase_faces (i : Fin (k+1)) (z : M.C (k+1))
    (early : ∀ j : Fin (k+2), j < i.castSucc → faceCFinsupp M j z = 0)
    (j : Fin (k+2)) (hj : j ≤ i.castSucc) :
    faceCFinsupp M j (z - pullLin M i.predAbove (faceCFinsupp M i.castSucc z)) = 0 := by
  rw [map_sub]
  rcases hj.eq_or_lt with rfl | h
  · unfold faceCFinsupp
    rw [pullLin_comp i.predAbove i.castSucc.succAbove, skip_dup, pullLin_id, sub_self]
  · rw [early j h]
    unfold faceCFinsupp
    rw [pullLin_comp i.castSucc.succAbove i.predAbove, pullLin_comp,
        pull_miss (early j h) (early_collapse i j h), sub_self]

end HTRange.MooreStep
