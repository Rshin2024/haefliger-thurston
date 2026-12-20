import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace HTNegative

/-- The initial scale times the sum is always bounded. Below unit scale
the second estimate reserves the cost of one more small summand. -/
private theorem r_lac_bounds (n : ℕ) (u B : ℝ) (hu : 0 ≤ u) (hB : 1 ≤ B)
    (f : Fin n → ℝ) (hs : ∀ l, |f l| ≤ B * ((2 : ℝ)^l.val * u))
    (hl : ∀ l, |f l| * ((2 : ℝ)^l.val * u) ≤ B) :
    |∑ l, f l| * u ≤ 2 * B ∧ (u ≤ 1 → |∑ l, f l| + B * u ≤ 4 * B) := by
  have hB0 : 0 ≤ B := by linarith
  induction n generalizing u with
  | zero =>
    simp only [Fin.sum_univ_zero, abs_zero, zero_mul, zero_add]
    constructor
    · linarith
    · intro h
      linarith [mul_le_mul_of_nonneg_left h hB0]
  | succ n ih =>
    have hs0 : |f 0| ≤ B * u := by simpa using hs 0
    have hl0 : |f 0| * u ≤ B := by simpa using hl 0
    obtain ⟨ha, hb⟩ := ih (2 * u) (by linarith) (fun i => f i.succ)
      (fun i => by simpa only [Fin.val_succ, pow_succ, mul_assoc] using hs i.succ)
      (fun i => by simpa only [Fin.val_succ, pow_succ, mul_assoc] using hl i.succ)
    rw [Fin.sum_univ_succ]
    have ht := abs_add_le (f 0) (∑ i : Fin n, f i.succ)
    constructor
    · linarith only [ha, hl0, mul_le_mul_of_nonneg_right ht hu]
    · intro h
      rcases le_total (2 * u) 1 with hsmall | hlarge
      · linarith only [ht, hs0, hb hsmall]
      · have htail := mul_le_mul_of_nonneg_left hlarge
          (abs_nonneg (∑ i : Fin n, f i.succ))
        linarith only [ht, hs0, ha, htail, mul_le_mul_of_nonneg_left h hB0]

theorem r_lac_sum (n : ℕ) (u B : ℝ) (hu : 0 ≤ u) (hB : 1 ≤ B)
    (f : Fin n → ℝ) (hs : ∀ l, |f l| ≤ B * ((2 : ℝ)^l.val * u))
    (hl : ∀ l, |f l| * ((2 : ℝ)^l.val * u) ≤ B) : |∑ l, f l| ≤ 4 * B := by
  obtain ⟨ha, hb⟩ := r_lac_bounds n u B hu hB f hs hl
  rcases le_total u 1 with h | h
  · exact (le_add_of_nonneg_right (mul_nonneg (by linarith : 0 ≤ B) hu)).trans (hb h)
  · linarith only [ha, hB, mul_le_mul_of_nonneg_left h (abs_nonneg (∑ l, f l))]

end HTNegative
