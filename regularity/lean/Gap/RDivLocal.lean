import Gap.Targets

/-! A power bound for the prime-power factors in the divisor count. -/

namespace Gap.R

/-- For the finitely many small bases, grouping the exponent into blocks of
length m + 1 gives the uniform constant (m + 1)^m. -/
private theorem blocks (m e : ℕ) : (e + 1)^m ≤ (m + 1)^m * 2^e := by
  let q := e / (m + 1)
  have hq : e + 1 ≤ (m + 1) * (q + 1) :=
    Nat.lt_mul_div_succ e (Nat.succ_pos m)
  have hm : q * m ≤ e :=
    (Nat.mul_le_mul_left q (Nat.le_succ m)).trans (Nat.div_mul_le_self e (m + 1))
  calc
    _ ≤ ((m + 1) * 2^q)^m :=
      Nat.pow_le_pow_left (hq.trans (Nat.mul_le_mul_left _ q.lt_two_pow_self)) m
    _ = (m + 1)^m * 2^(q*m) := by rw [mul_pow, pow_mul]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hm)

/-- A constant is needed only for the bases below 2^m. -/
theorem prime_power (m : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (p e : ℕ), 2 ≤ p →
    ((e+1 : ℕ) : ℝ)^m ≤ (if p < 2^m then C else 1) * (p : ℝ)^e := by
  refine ⟨((m+1 : ℕ) : ℝ)^m, one_le_pow₀ (by exact_mod_cast Nat.succ_pos m), ?_⟩
  intro p e hp
  split
  · have h := (blocks m e).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp e))
    exact_mod_cast h
  · rename_i h
    rw [one_mul]
    have he : (e+1)^m ≤ p^e := by
      calc
        _ ≤ (2^e)^m := Nat.pow_le_pow_left e.lt_two_pow_self m
        _ = (2^m)^e := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
        _ ≤ _ := Nat.pow_le_pow_left (Nat.le_of_not_lt h) _
    exact_mod_cast he

end Gap.R
