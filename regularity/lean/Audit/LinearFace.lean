import Audit.Linear
import Audit.Normal

/-! # Consecutive linear arrows and the ordinary bar faces -/
noncomputable section
namespace RegularityProfile.Audit

abbrev LinearString (n k : ℕ) := Fin k → (Matrix n)ˣ

def linearStringFace (n k : ℕ) (p : V (k+1)) (s : LinearString n (k+1)) :
    LinearString n k :=
  linearHomeo n k (linearFace n k p ((linearHomeo n (k+1)).symm s))

variable {n k : ℕ}

theorem linearHomeo_face (x : LinearNerve n (k+1)) (p : V (k+1)) :
    linearHomeo n k (linearFace n k p x) =
      linearStringFace n k p (linearHomeo n (k+1) x) := by
  rw [linearStringFace, Homeomorph.symm_apply_apply]

theorem continuous_linearStringFace (n k : ℕ) (p : V (k+1)) :
    Continuous (linearStringFace n k p) :=
  (linearHomeo n k).continuous.comp ((linearFace_continuous n k p).comp
    (linearHomeo n (k+1)).symm.continuous)

theorem linearHomeo_linearFace_arrow (x : LinearNerve n (k+1)) (p : V (k+1)) (i : Fin k) :
    linearHomeo n k (linearFace n k p x) i =
      if i.val+1 < p.val then linearHomeo n (k+1) x i.castSucc
      else if p.val ≤ i.val then linearHomeo n (k+1) x i.succ
      else linearHomeo n (k+1) x i.succ * linearHomeo n (k+1) x i.castSucc := by
  change linearEdge x (p.succAbove i.castSucc) (p.succAbove i.succ) = _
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
  exact linearEdge_mul x i.castSucc.castSucc i.castSucc.succ i.succ.succ

/-- At a deleted interior vertex the later matrix acts on the left. -/
theorem linearStringFace_arrow (s : LinearString n (k+1)) (p : V (k+1)) (i : Fin k) :
    linearStringFace n k p s i =
      if i.val+1 < p.val then s i.castSucc
      else if p.val ≤ i.val then s i.succ
      else s i.succ * s i.castSucc := by
  obtain ⟨x, rfl⟩ := (linearHomeo n (k+1)).surjective s
  rw [← linearHomeo_face, linearHomeo_linearFace_arrow]

theorem linearStringFace_first (s : LinearString n (k+1)) (i : Fin k) :
    linearStringFace n k 0 s i = s i.succ := by
  simp [linearStringFace_arrow]

theorem linearStringFace_last (s : LinearString n (k+1)) (i : Fin k) :
    linearStringFace n k (Fin.last (k+1)) s i = s i.castSucc := by
  rw [linearStringFace_arrow, ite_eq_left (by simp [i.isLt])]

theorem linearStringFace_inner (s : LinearString n (k+1)) (i : Fin k) :
    linearStringFace n k i.castSucc.succ s i = s i.succ * s i.castSucc := by
  simp only [linearStringFace_arrow, Fin.val_succ, Fin.val_castSucc, lt_self_iff_false,
    Nat.not_succ_le_self, ite_false]

end RegularityProfile.Audit
