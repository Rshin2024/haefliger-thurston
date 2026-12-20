import Audit.StringsCore

/-! # Deleting a vertex in a consecutive germ string -/
noncomputable section
namespace RegularityProfile.Audit
variable [Regularity] {n k : ℕ}

def stringFace (n k : ℕ) (p : V (k+1)) (s : GermString n (k+1)) : GermString n k :=
  adjacent (germFace n k p (completeString s))

theorem stringFace_adjacent (x : GermNerve n (k+1)) (p : V (k+1)) :
    stringFace n k p (adjacent x) = adjacent (germFace n k p x) := by
  rw [stringFace, complete_adjacent]

theorem stringFace_vertex (s : GermString n (k+1)) (p : V (k+1)) (i : V k) :
    (stringFace n k p s).val.1 i = s.val.1 (p.succAbove i) := rfl

theorem adjacent_germFace_arrow (x : GermNerve n (k+1)) (p : V (k+1)) (i : Fin k) :
    (adjacent (germFace n k p x)).val.2 i =
      if i.val+1 < p.val then (adjacent x).val.2 i.castSucc
      else if p.val ≤ i.val then (adjacent x).val.2 i.succ
      else compG ((adjacent x).val.2 i.castSucc) ((adjacent x).val.2 i.succ) := by
  change x.val.2 (p.succAbove i.castSucc) (p.succAbove i.succ) = _
  split
  · rw [Fin.succAbove_of_castSucc_lt _ _ (by change i.val < p.val; omega),
        Fin.succAbove_of_castSucc_lt _ _ (by change i.val+1 < p.val; omega)]
    rfl
  split
  · rw [Fin.succAbove_of_le_castSucc _ _ (by change p.val ≤ i.val; omega),
        Fin.succAbove_of_le_castSucc _ _ (by change p.val ≤ i.val+1; omega)]
    rfl
  rw [Fin.succAbove_of_castSucc_lt _ _ (by change i.val < p.val; omega),
      Fin.succAbove_of_le_castSucc _ _ (by change p.val ≤ i.val+1; omega)]
  exact (compG_eq (x.property.2.2 i.castSucc.castSucc i.castSucc.succ i.succ.succ)).symm

/-- A surviving pair of neighbors is unchanged. At the gap the two
old arrows are composed in source-to-target order. -/
theorem stringFace_arrow (s : GermString n (k+1)) (p : V (k+1)) (i : Fin k) :
    (stringFace n k p s).val.2 i =
      if i.val+1 < p.val then s.val.2 i.castSucc
      else if p.val ≤ i.val then s.val.2 i.succ
      else compG (s.val.2 i.castSucc) (s.val.2 i.succ) := by
  rw [stringFace, adjacent_germFace_arrow, adjacent_complete]

theorem stringFace_first (s : GermString n (k+1)) (i : Fin k) :
    (stringFace n k 0 s).val.2 i = s.val.2 i.succ := by
  simp [stringFace_arrow]

theorem stringFace_last (s : GermString n (k+1)) (i : Fin k) :
    (stringFace n k (Fin.last (k+1)) s).val.2 i = s.val.2 i.castSucc := by
  rw [stringFace_arrow, ite_eq_left (by simp [i.isLt])]

theorem stringFace_inner (s : GermString n (k+1)) (i : Fin k) :
    Composite (s.val.2 i.castSucc) (s.val.2 i.succ)
      ((stringFace n k i.castSucc.succ s).val.2 i) := by
  simp only [stringFace_arrow, Fin.val_succ, Fin.val_castSucc, lt_self_iff_false,
    Nat.not_succ_le_self, ite_false]
  exact compG_sound ((s.property i.castSucc).2.trans (s.property i.succ).1.symm)

theorem differentiate_adjacent (x : GermNerve n k) (i : Fin k) :
    (differentiate x).val i.castSucc i.succ = derivative ((adjacent x).val.2 i) := rfl

end RegularityProfile.Audit
