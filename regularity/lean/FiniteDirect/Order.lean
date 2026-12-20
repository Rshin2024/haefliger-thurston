import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! # A positive finite order for the geometric comparison -/
namespace FiniteDirect

/-- The order of differentiability used by the groupoid, transport, and
spatial calculations. The parameter is constant throughout each proof. -/
class Regularity where
  pred : ℕ

abbrev order [s : Regularity] : ℕ := s.pred + 1
open scoped ContDiff

@[simp] theorem order_pos [s : Regularity] : 0 < order := Nat.succ_pos _
@[simp] theorem order_ge_one [s : Regularity] : 1 ≤ order := Nat.succ_pos _

@[simp] theorem cast_order_pos [s : Regularity] : 0 < (order : ℕ∞ω) := by
  exact_mod_cast order_pos

@[simp] theorem cast_order_ge_one [s : Regularity] : 1 ≤ (order : ℕ∞ω) := by
  exact_mod_cast order_ge_one

@[simp] theorem cast_order_ne_zero [s : Regularity] : (order : ℕ∞ω) ≠ 0 :=
  ne_of_gt cast_order_pos

end FiniteDirect
