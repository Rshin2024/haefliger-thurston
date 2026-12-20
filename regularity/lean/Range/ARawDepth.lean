import Range.ARawRes

/-! Refining the grid preserves both endpoint readings and shifts each raw digit. -/
noncomputable section
namespace HTRange.A

variable {d B L J : ℕ}

lemma phase_depth (hB : 0 < B) (j x : ℕ) :
    phase B (j+1) (B*x) = phase B j x := by
  have hb : (B : ℝ) ≠ 0 := (Nat.cast_pos.mpr hB).ne'
  rw [phase, phase, pow_succ' B j, Nat.mul_mod_mul_left, Nat.cast_mul,
    pow_succ', mul_div_mul_left _ _ hb]

lemma raw_depth (P : Path d B L J) (hB : 0 < B) (j x : ℕ) :
    raw P (j+1) (B*x) = raw P j x := by
  cases j with
  | zero =>
    simp only [raw, digit, phase, pow_zero, Nat.div_one, Nat.mul_mod_right,
      Nat.mod_one, Nat.cast_zero, zero_div, P.start]
  | succ j =>
    rw [raw, raw, phase_depth hB, digit, digit, pow_succ' B j, Nat.mul_div_mul_left _ _ hB]

lemma ramp_depth (hB : 0 < B) (j x : ℕ) : ramp B (j+1) (B*x) = ramp B j x := by
  have hb : (B : ℝ) ≠ 0 := (Nat.cast_pos.mpr hB).ne'
  rw [ramp, ramp, Nat.cast_mul, pow_succ',
    show 4 * (B : ℝ) * (B * x : ℝ) = B * (4 * (B : ℝ) * x) by ring,
    mul_div_mul_left _ _ hb]

private lemma ramp_zero (hB : 0 < B) {x : ℕ} (hx : 0 < x) : ramp B 0 x = 0 := by
  have hb : 1 ≤ (B : ℝ) := Nat.one_le_cast.mpr hB
  have h : 1 ≤ (x : ℝ) := Nat.one_le_cast.mpr hx
  rw [ramp, pow_zero, div_one, max_eq_left]
  nlinarith

lemma ramp_depth_zero (hB : 0 < B) (x : ℕ) : ramp B 0 (B*x) = ramp B 0 x := by
  by_cases hx : x = 0
  · rw [hx, mul_zero]
  · have hp := Nat.pos_of_ne_zero hx
    rw [ramp_zero hB (Nat.mul_pos hB hp), ramp_zero hB hp]

lemma read_depth (P : Path d B L J) (hB : 0 < B) (m j x : ℕ) :
    read P (m+1) (j+1) (B*x) = read P m j x := by
  simp only [read, raw_depth P hB, pow_succ' B m, ← Nat.mul_sub, ramp_depth hB]

lemma read_depth_zero (P : Path d B L J) (hB : 0 < B) (m x : ℕ) :
    read P (m+1) 0 (B*x) = read P m 0 x := by
  simp only [read, raw, pow_succ' B m, ← Nat.mul_sub, ramp_depth_zero hB]

end HTRange.A
