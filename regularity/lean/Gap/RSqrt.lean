import Gap.RBase
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Summing the nonzero diagonal differences in the near trace estimate. -/
namespace Gap.R

/-- The reciprocal square roots are bounded by successive increments of
twice the square root, including the first increment from zero. -/
theorem sum_inv_sqrt (m : ℕ) :
    (∑ l ∈ Finset.Icc 1 m, 1 / Real.sqrt (l : ℝ)) ≤ 2 * Real.sqrt m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le m)), Nat.cast_succ]
    have hp : 0 < Real.sqrt ((m : ℝ)+1) := by positivity
    have hi : 1 / Real.sqrt ((m : ℝ)+1) ≤
        2 * (Real.sqrt ((m : ℝ)+1) - Real.sqrt m) := by
      apply (div_le_iff₀ hp).mpr
      nlinarith only [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) m),
        Real.sq_sqrt (show 0 ≤ (m : ℝ)+1 by positivity),
        sq_nonneg (Real.sqrt ((m : ℝ)+1) - Real.sqrt m)]
    exact (add_le_add ih hi).trans_eq (by ring)

private theorem sqrt_cutoff {X : ℝ} {D m : ℕ} (hX : 10 ≤ X)
    (hm : (m : ℝ) ≤ 2*X*D) :
    Real.sqrt D * (2 * Real.sqrt m) ≤ X^2 * D := by
  have hx : 0 ≤ X := by linarith
  have hd : 0 ≤ (D : ℝ) := Nat.cast_nonneg _
  have hs : Real.sqrt (2*X) ≤ X := (Real.sqrt_le_left hx).mpr (by nlinarith)
  have ht : 2 * Real.sqrt (2*X) ≤ X^2 := by nlinarith
  calc
    _ ≤ Real.sqrt D * (2 * Real.sqrt (2*X*D)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hm) (by norm_num))
        (Real.sqrt_nonneg _)
    _ = 2 * Real.sqrt (2*X) * (Real.sqrt D * Real.sqrt D) := by
      rw [Real.sqrt_mul (show 0 ≤ 2*X by positivity)]
      ring
    _ ≤ _ := by
      rw [Real.mul_self_sqrt hd]
      exact mul_le_mul_of_nonneg_right ht hd

theorem sqrt_sum {X : ℝ} {D : ℕ} (hX : 10 ≤ X) (hd : 1 ≤ D) :
    (∑ l ∈ Finset.Icc 1 ⌊2*X*D⌋₊, X^4 * ((X^205 * Real.sqrt D) / Real.sqrt (l : ℝ))) ≤
      X^211 * D := by
  have hx : 0 < X := by linarith
  have hd' : 0 < (D : ℝ) := Nat.cast_pos.mpr hd
  let m := ⌊2*X*D⌋₊
  have hm : (m : ℝ) ≤ 2*X*D := Nat.floor_le (by positivity)
  calc
    _ = X^4 * ((X^205 * Real.sqrt D) *
          (∑ l ∈ Finset.Icc 1 m, 1 / Real.sqrt (l : ℝ))) := by
      simp only [Finset.mul_sum, ← mul_div_assoc, mul_one, m]
    _ ≤ X^4 * ((X^205 * Real.sqrt D) * (2 * Real.sqrt m)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (sum_inv_sqrt m) (by positivity)) (by positivity)
    _ = X^4 * (X^205 * (Real.sqrt D * (2 * Real.sqrt m))) := by
      rw [mul_assoc (X^205)]
    _ ≤ X^4 * (X^205 * (X^2 * D)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (sqrt_cutoff hX hm) (by positivity)) (by positivity)
    _ = _ := by
      rw [← mul_assoc (X^205), ← mul_assoc (X^4), ← pow_add, ← pow_add]

end Gap.R
