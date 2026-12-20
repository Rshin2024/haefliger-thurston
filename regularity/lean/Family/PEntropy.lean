import Family.PBasis

namespace HTFamily.P

/-- A dimension-dependent exponential bound on the number of quantized probes. -/
theorem probe_count (d : ℕ) (B : ℝ) (hB : 1 ≤ B) :
    ∃ L : ℝ, 0 < L ∧ ∀ X : ℝ, 1 ≤ X → ∀ m k : ℕ,
      (m : ℝ) ≤ B * X^6 → (k : ℝ) ≤ B * X^12 →
      ((k^(slots d*m^(2*d)) : ℕ) : ℝ) ≤ Real.exp (L * X^(12*d+1)) := by
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  have hs : 0 < slots d := Nat.zero_lt_succ _
  refine ⟨(slots d : ℝ) * B^(2*d) * (12 * B), by positivity, ?_⟩
  intro X hX m k hm hk
  have hX₀ : 0 < X := zero_lt_one.trans_le hX
  have he : B * X ≤ Real.exp (B * X) :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  have hk' : (k : ℝ) ≤ Real.exp ((12 : ℕ) * (B * X)) := by
    rw [Real.exp_nat_mul]
    calc
      (k : ℝ) ≤ B * X^12 := hk
      _ ≤ B^12 * X^12 := mul_le_mul_of_nonneg_right (le_self_pow₀ hB (by decide)) (by positivity)
      _ = (B * X)^12 := (mul_pow B X 12).symm
      _ ≤ Real.exp (B * X)^12 := pow_le_pow_left₀ (by positivity) he 12
  rw [Nat.cast_pow]
  refine (pow_le_pow_left₀ (Nat.cast_nonneg k) hk' (slots d*m^(2*d))).trans ?_
  rw [← Real.exp_nat_mul, Real.exp_le_exp, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  calc
    _ ≤ (slots d : ℝ) * (B * X^6)^(2*d) * (12 * (B * X)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg m) hm (2*d))
          (by positivity)) (by positivity)
    _ = (slots d : ℝ) * B^(2*d) * (12 * B) * X^(12*d+1) := by
      rw [mul_pow, ← pow_mul, show 6*(2*d) = 12*d by ring, pow_succ]
      ring

end HTFamily.P
