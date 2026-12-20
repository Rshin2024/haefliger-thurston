import Range.Base

/-! Vertex-map identities for the normalization of a cycle by its successive faces. -/
namespace HTRange.MooreStep

variable {k : ℕ}

private theorem drop_val {n : ℕ} (i : Fin (n+1)) (x : Fin n) :
    (i.succAbove x).val = if x.val < i.val then x.val else x.val + 1 := by
  by_cases h : x.val < i.val
  · rw [Fin.succAbove_of_castSucc_lt i x h, ite_eq_left h]
    rfl
  · rw [Fin.succAbove_of_le_castSucc i x (le_of_not_gt h), ite_eq_right h]
    rfl

private theorem dup_val {n : ℕ} (i : Fin n) (x : Fin (n+1)) :
    (i.predAbove x).val = if i.val < x.val then x.val - 1 else x.val := by
  by_cases h : i.val < x.val
  · rw [Fin.predAbove_of_castSucc_lt i x h, ite_eq_left h]
    rfl
  · rw [Fin.predAbove_of_le_castSucc i x (le_of_not_gt h), ite_eq_right h]
    rfl

theorem skip_dup {n : ℕ} (i : Fin n) :
    i.predAbove ∘ i.castSucc.succAbove = id :=
  funext (Fin.predAbove_succAbove i)

theorem skip_dup_next {n : ℕ} (i : Fin n) :
    i.predAbove ∘ i.succ.succAbove = id := by
  funext x
  apply Fin.ext
  simp only [Function.comp_apply, id_eq, dup_val, drop_val, Fin.val_succ]
  split_ifs <;> omega

theorem early_drop (i : Fin (k+1)) (j : Fin (k+2)) (h : j < i.castSucc)
    (x : Fin (k+2)) : (i.castSucc.predAbove ∘ j.castSucc.succAbove) x ≠ j := by
  change j.val < i.val at h
  apply Fin.ne_of_val_ne
  simp only [Function.comp_apply, dup_val, drop_val, Fin.val_castSucc]
  split_ifs <;> omega

theorem late_drop (i : Fin (k+1)) (j : Fin (k+2)) (h : i.castSucc < j) :
    i.castSucc.predAbove ∘ j.succ.succAbove = j.succAbove ∘ i.predAbove := by
  change i.val < j.val at h
  funext x
  apply Fin.ext
  simp only [Function.comp_apply, dup_val, drop_val, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> omega

theorem early_collapse (i : Fin (k+1)) (j : Fin (k+2)) (h : j < i.castSucc)
    (x : Fin (k+1)) : ((i.castSucc.succAbove ∘ i.predAbove) ∘ j.succAbove) x ≠ j := by
  change j.val < i.val at h
  apply Fin.ne_of_val_ne
  simp only [Function.comp_apply, dup_val, drop_val, Fin.val_castSucc]
  split_ifs <;> omega

end HTRange.MooreStep
