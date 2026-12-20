import Range.SBottomStair
import Range.SPointBase

/-! Reading Boolean lower vertices as corners of the parameter simplex. -/
noncomputable section
namespace HTRange.S

variable {p B : ℕ}

/-- A zero digit prevents the string of initial ones reaching the last index. -/
theorem leading_ne_last_of_zero (v : Fin p → ℕ) (j : Fin p) (hj : v j = 0) :
    leading v ≠ Fin.last p := by
  induction p with
  | zero => exact Fin.elim0 j
  | succ p ih =>
    rw [leading]
    split
    · rename_i h
      cases j using Fin.cases with
      | zero => exact (Nat.zero_ne_one (hj.symm.trans h)).elim
      | succ j =>
        rw [← Fin.succ_last]
        exact Fin.succ_injective _ |>.ne (ih (Fin.tail v) j hj)
    · intro he
      have h := congrArg Fin.val he
      simp only [Fin.val_zero, Fin.val_last] at h
      exact Nat.succ_ne_zero _ h.symm

/-- The initial run of ones cannot stop immediately before another one. -/
theorem leading_ne_castSucc_of_one (v : Fin p → ℕ) (j : Fin p) (hj : v j = 1) :
    leading v ≠ j.castSucc := by
  induction p with
  | zero => exact Fin.elim0 j
  | succ p ih =>
    rw [leading]
    cases j using Fin.cases with
    | zero => rw [ite_eq_left hj, Fin.castSucc_zero]; exact Fin.succ_ne_zero _
    | succ j =>
      rw [← Fin.succ_castSucc]
      split
      · exact Fin.succ_injective _ |>.ne (ih (Fin.tail v) j hj)
      · exact (Fin.succ_ne_zero _).symm

@[simp] theorem leading_stair (i : Fin (p+1)) : leading (stair p i).2 = i := by
  induction p with
  | zero => apply Fin.ext; omega
  | succ p ih =>
    cases i using Fin.cases with
    | zero => rw [stair_zero]; exact leading_zero _
    | succ i =>
      rw [stair_succ]
      exact (leading_cons _).trans (congrArg Fin.succ (ih i))

theorem point_corner_addr (a : Addr p) (h : a.1 = 0 ∧ ∀ j, a.2 j ≤ 1) :
    point B a = stdSimplex.vertex (leading a.2) := by
  have e : a = (0,a.2) := Prod.ext h.1 rfl
  conv_lhs => rw [e]
  exact point_corner _ h.2

theorem point_stair (B : ℕ) (i : Fin (p+1)) :
    point B (stair p i) = stdSimplex.vertex i := by
  have e : stair p i = (0, (stair p i).2) := Prod.ext (stair_time i) rfl
  conv_lhs => rw [e]
  rw [point_corner _ (stair_bool i), leading_stair]

end HTRange.S

