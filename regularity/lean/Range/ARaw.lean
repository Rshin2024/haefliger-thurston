import Range.ARawDepth

/-! Uniform adjacent-coordinate estimates for the endpoint-corrected digits. -/
noncomputable section
namespace HTRange.A

variable {d B L J : ℕ}

/-- At a carry the old interval ends at phase one, identified with phase zero
of the successor digit by the path's seam law. -/
lemma raw_succ (P : Path d B L J) (hB : 0 < B) (j x : ℕ) :
    raw P (j+1) (x+1) = P.val (digit B j x) (phase B j x + 1/(B:ℝ)^j) := by
  have hd : 0 < B^j := pow_pos hB j
  by_cases h : x % B^j + 1 < B^j
  · have hm : (x+1) % B^j = x % B^j + 1 := by
      rw [← Nat.mod_add_mod x (B^j) 1, Nat.mod_eq_of_lt h]
    have hdig : digit B j (x+1) = digit B j x := by
      rw [digit, digit, Nat.succ_div_of_mod_ne_zero (by rw [hm]; exact Nat.succ_ne_zero _ : (x+1) % B^j ≠ 0)]
    rw [raw, hdig, phase, phase, hm, Nat.cast_add, Nat.cast_one, add_div]
  · have htop : x % B^j + 1 = B^j :=
      Nat.le_antisymm (Nat.mod_lt x hd) (Nat.le_of_not_lt h)
    have hm : (x+1) % B^j = 0 := by
      rw [← Nat.mod_add_mod x (B^j) 1, htop, Nat.mod_self]
    have hdig : digit B j (x+1) = (digit B j x + 1) % B := by
      rw [digit, digit, Nat.succ_div_of_mod_eq_zero hm, Nat.mod_add_mod]
    have hp : phase B j x + 1/(B:ℝ)^j = 1 := by
      have he : ((x % B^j : ℕ) : ℝ) + 1 = (B : ℝ)^j := by exact_mod_cast htop
      rw [phase, ← add_div, he, div_self (by positivity)]
    rw [raw, hdig, hp, P.seam (digit B j x) (Nat.mod_lt _ hB), phase, hm, Nat.cast_zero, zero_div]

lemma raw_step (P : Path d B L J) (hB : 0 < B) (j x : ℕ) :
    (∀ i, |(raw P j (x+1)).1 i - (raw P j x).1 i| ≤
      P.lip.choose * ((B : ℝ)/(B : ℝ)^j)) ∧
    |(raw P j (x+1)).2 - (raw P j x).2| ≤ P.lip.choose * ((B : ℝ)/(B : ℝ)^j) := by
  cases j with
  | zero =>
    have hk := P.lip.choose_spec.1
    have h : 0 ≤ P.lip.choose * ((B : ℝ)/(B : ℝ)^0) := by positivity
    simp only [raw, sub_self, abs_zero, h, implies_true, and_self]
  | succ j =>
    have h := P.lip.choose_spec.2 (digit B j x)
      (phase B j x + 1/(B:ℝ)^j) (phase B j x)
    rw [add_sub_cancel_left, abs_of_pos (by positivity : 0 < 1/(B:ℝ)^j)] at h
    have hb : (B : ℝ) ≠ 0 := (Nat.cast_pos.mpr hB).ne'
    have eq : (B:ℝ)/(B:ℝ)^(j+1) = 1/(B:ℝ)^j := by
      rw [pow_succ', ← mul_div_mul_left 1 ((B:ℝ)^j) hb, mul_one]
    rw [raw_succ P hB j x, raw, eq]
    exact h

lemma ramp_step (B j x : ℕ) :
    |ramp B j (x+1) - ramp B j x| ≤ 4 * ((B:ℝ)/(B:ℝ)^j) := by
  unfold ramp
  rw [max_comm 0, max_comm 0]
  apply (abs_max_sub_max_le_abs _ _ _).trans
  push_cast
  rw [show 1 - 4 * (B:ℝ) * (x + 1 : ℝ) / (B:ℝ)^j -
       (1 - 4 * (B:ℝ) * x / (B:ℝ)^j) = -(4 * ((B:ℝ)/(B:ℝ)^j)) by ring,
       abs_neg, abs_of_nonneg (by positivity)]

lemma stepCost_pos (P : Path d B L J) (hB : 0 < B) : 0 < stepCost P := by
  unfold stepCost
  have hk := P.lip.choose_spec.1
  positivity

/-- In the first private coordinate the two ramps have weights four and
eight. All other coordinates vary only through the path. -/
theorem read_step (P : Path d B L J) (hB : 0 < B) (m j x : ℕ) (hx : x < B^m) :
    (∀ i, |(read P m j (x+1)).1 i - (read P m j x).1 i| ≤ stepCost P / (B:ℝ)^j) ∧
    |(read P m j (x+1)).2 - (read P m j x).2| ≤ stepCost P / (B:ℝ)^j := by
  have hr := raw_step P hB j x
  have he : stepCost P / (B:ℝ)^j =
      P.lip.choose * ((B:ℝ) / (B:ℝ)^j) + 48 * ((B:ℝ) / (B:ℝ)^j) := by
    unfold stepCost
    ring
  have hk : P.lip.choose * ((B:ℝ) / (B:ℝ)^j) ≤ stepCost P / (B:ℝ)^j := by
    rw [he]
    exact le_add_of_nonneg_right (by positivity)
  refine ⟨?_, hr.2.trans hk⟩
  intro i
  by_cases hi : i.val = 0
  · have hl := abs_le.mp (ramp_step B j x)
    have hu := abs_le.mp (ramp_step B j (B^m - (x+1)))
    have hback : B^m - (x+1) + 1 = B^m - x := by omega
    rw [hback] at hu
    have h := abs_le.mp (hr.1 i)
    simp only [read, hi, ite_true, he]
    rw [abs_le]
    constructor <;> linarith only [hl.1, hl.2, hu.1, hu.2, h.1, h.2]
  · simpa only [read, hi, ite_false, sub_zero] using (hr.1 i).trans hk

end HTRange.A
