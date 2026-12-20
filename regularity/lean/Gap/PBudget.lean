import Gap.Targets

namespace Gap.P

/-- Sum the trace bounds for the possible word levels and the remaining tail. -/
theorem trace_budget {X : ℝ} {j : ℕ} (hx : 2 ≤ X) (hj : (4 : ℝ)^j ≤ X) :
    ((j+1 : ℕ) : ℝ) * (2 / X^23) + 1 / X^24 ≤ 1 / X^16 := by
  have count (k : ℕ) : ((k+1 : ℕ) : ℝ) ≤ 4^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, pow_succ]
      linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4) (n := k)]
  have h1 : 1 ≤ X := le_trans (by norm_num : (1 : ℝ) ≤ 2) hx
  have h0 := zero_lt_one.trans_le h1
  have h6 : 3 ≤ X^6 :=
    (by norm_num : (3 : ℝ) ≤ 2^6).trans (pow_le_pow_left₀ (by norm_num) hx 6)
  calc
    _ ≤ X * (2 / X^23) + 1 / X^22 := by
      refine add_le_add (mul_le_mul_of_nonneg_right ((count j).trans hj) (by positivity)) ?_
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ h1 (by decide))
    _ = 3 / X^22 := by
      rw [pow_succ X 22, ← mul_div_assoc, mul_comm X 2, mul_div_mul_right _ _ h0.ne', ← add_div]
      norm_num
    _ ≤ 1 / X^16 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, show X^22 = X^6 * X^16 by ring]
      exact mul_le_mul_of_nonneg_right h6 (by positivity)

end Gap.P
