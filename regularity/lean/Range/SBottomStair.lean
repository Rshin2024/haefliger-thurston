import Range.Address
import Mathlib.Data.Fin.Tuple.Basic

/-! The ordered lower staircase and its Boolean coordinates. -/
namespace HTRange.S

/-- The time-zero word through the vertices with successively longer initial strings of ones. -/
def stair : (p : ℕ) → Fin (p+1) → Addr p
  | 0 => fun _ => (0,0)
  | p+1 => Fin.cons (0,0) (fun i => (0, Fin.cons 1 (stair p i).2))

@[simp] theorem stair_zero (p : ℕ) : stair p 0 = (0,0) := by
  cases p <;> simp [stair]

@[simp] theorem stair_succ {p : ℕ} (i : Fin (p+1)) :
    stair (p+1) i.succ = (0, Fin.cons 1 (stair p i).2) := by
  simp only [stair, Fin.cons_succ]

@[simp] theorem stair_time {p : ℕ} (i : Fin (p+1)) : (stair p i).1 = 0 := by
  cases p with
  | zero => rfl
  | succ p => cases i using Fin.cases <;> simp

theorem stair_coord {p : ℕ} (i : Fin (p+1)) (j : Fin p) :
    (stair p i).2 j = if j.val < i.val then 1 else 0 := by
  induction p with
  | zero => exact Fin.elim0 j
  | succ p ih =>
    cases i using Fin.cases with
    | zero => simp
    | succ i =>
      cases j using Fin.cases with
      | zero => simp
      | succ j => simp [ih]

theorem stair_bool {p : ℕ} (i : Fin (p+1)) (j : Fin p) : (stair p i).2 j ≤ 1 := by
  rw [stair_coord]
  split <;> decide

@[simp] theorem stair_last {p : ℕ} (j : Fin p) : (stair p (Fin.last p)).2 j = 1 := by
  rw [stair_coord, Fin.val_last, ite_eq_left j.isLt]

end HTRange.S

