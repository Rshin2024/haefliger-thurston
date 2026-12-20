import Range.ARawDef

/-! Recovering a digit and its phase from the successive residue tests. -/
noncomputable section
namespace HTRange.A

variable {d B L J : ℕ}

lemma raw_eq (P : Path d B L J) {j x y : ℕ} (h : x % B^j = y % B^j) :
    raw P j x = raw P j y := by
  cases j with
  | zero => rfl
  | succ j =>
    rw [pow_succ] at h
    have hd : digit B j x = digit B j y := by
      unfold digit
      rw [← Nat.mod_mul_right_div_self, h, Nat.mod_mul_right_div_self]
    have hp : phase B j x = phase B j y := by
      have e : x % B^j = y % B^j := by
        rw [← Nat.mod_mul_right_mod x (B^j) B, h, Nat.mod_mul_right_mod]
      rw [phase, phase, e]
    rw [raw, raw, hd, hp]

lemma raw_sep (P : Path d B L J) (hB : 0 < B) {j x y : ℕ}
    (h : x % B^j = y % B^j) (hne : x % B^(j+1) ≠ y % B^(j+1)) :
    (∃ i, 1/(4*L : ℝ) ≤ |(raw P (j+1) x).1 i - (raw P (j+1) y).1 i|) ∨
    1/(4*J : ℝ) ≤ |(raw P (j+1) x).2 - (raw P (j+1) y).2| := by
  have hd : digit B j x ≠ digit B j y := by
    intro he
    apply hne
    unfold digit at he
    rw [pow_succ, Nat.mod_mul, Nat.mod_mul (x := y), h, he]
  have hp : phase B j x = phase B j y := by rw [phase, phase, h]
  simp only [raw, hp]
  exact P.sep _ _ (Nat.mod_lt _ hB) (Nat.mod_lt _ hB) hd _

end HTRange.A
