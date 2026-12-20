import Range.ACollarBasic

/-! An active ramp can only decrease a private component whose raw value is zero. -/
noncomputable section
namespace HTRange.A
variable {d B L J m l j x y : ℕ}

namespace Collar

lemma prev_small (h : 4*B*x < B^(j+1)) : 4*x < B^j := by
  rw [pow_succ', Nat.mul_comm 4 B, Nat.mul_assoc] at h
  exact Nat.lt_of_mul_lt_mul_left h

lemma raw_lower (P : Path d B L J) (hB : 2 ≤ B) (h : 4*B*x < B^j) :
    raw P j x = 0 := by
  cases j with
  | zero => rfl
  | succ j =>
    have hb : 0 < (B : ℝ) := Nat.cast_pos.mpr (by omega)
    have hs := prev_small h
    have hl : x < B^j := by omega
    have hd : digit B j x = 0 := by rw [digit, Nat.div_eq_of_lt hl, Nat.zero_mod]
    have hp : phase B j x ≤ 1/4 := by
      rw [phase, Nat.mod_eq_of_lt hl, div_le_iff₀ (pow_pos hb _)]
      have h' : 4 * (x : ℝ) < (B : ℝ)^j := by exact_mod_cast hs
      linarith
    rw [raw, P.first _ hp, hd, P.start]

lemma raw_upper (P : Path d B L J) (hB : 2 ≤ B) (hx : x ≤ B^m)
    (hj : j ≤ m) (h : 4*B*(B^m-x) < B^j) : raw P j x = 0 := by
  by_cases he : x = B^m
  · rw [he, raw_finish P hj]
  cases j with
  | zero => rfl
  | succ j =>
    have hb : 0 < (B : ℝ) := Nat.cast_pos.mpr (by omega)
    have hs := prev_small h
    have hs' := shrink hB h
    have hd := upper_res hx (show j ≤ m by omega) (by omega)
    have hd' := upper_res hx hj (by omega)
    have hpos : 0 < B^m - x := by omega
    have h₁ := hd.resolve_left (Nat.ne_of_gt (Nat.add_pos_right _ hpos))
    have h₂ := hd'.resolve_left (Nat.ne_of_gt (Nat.add_pos_right _ hpos))
    rw [pow_succ B j, Nat.mod_mul] at h₂
    have ha : digit B j x + 1 = B := by
      apply Nat.eq_of_mul_eq_mul_left (show 0 < B^j from pow_pos (by omega) _)
      rw [Nat.mul_add, Nat.mul_one, digit]
      omega
    have hp : 3/4 ≤ phase B j x := by
      rw [phase, le_div_iff₀ (pow_pos hb _)]
      have hc : 3*B^j ≤ 4*(x % B^j) := by omega
      have h' : 3 * (B : ℝ)^j ≤ 4 * ((x % B^j : ℕ) : ℝ) := by exact_mod_cast hc
      linarith
    rw [raw, P.last _ hp, P.seam _ (show digit B j x < B by omega), ha, Nat.mod_self,
      P.start]

lemma read_le_raw (P : Path d B L J) (m j x : ℕ) (i : Fin d) :
    (read P m j x).1 i ≤ (raw P j x).1 i := by
  simp only [read]
  apply sub_le_self
  split
  · exact add_nonneg (mul_nonneg (by norm_num) (ramp_nonneg ..))
      (mul_nonneg (by norm_num) (ramp_nonneg ..))
  · exact le_refl _

lemma read_kept (P : Path d B L J) (hB : 2 ≤ B) (hx : x ≤ B^m) (hj : j ≤ m)
    (i : Fin d) (hi : 0 < (raw P j x).1 i) :
    (read P m j x).1 i = (raw P j x).1 i := by
  have hl : B^j ≤ 4*B*x := by
    by_contra! h
    rw [raw_lower P hB h] at hi
    exact (lt_irrefl 0) hi
  have hu : B^j ≤ 4*B*(B^m-x) := by
    by_contra! h
    rw [raw_upper P hB hx hj h] at hi
    exact (lt_irrefl 0) hi
  simp [read, ramp_off hB hl, ramp_off hB hu]

lemma read_diff (P : Path d B L J) (hB : 2 ≤ B) (hx : x ≤ B^m) (hy : y ≤ B^l)
    (hj : j ≤ m) (hj' : j ≤ l) (i : Fin d) :
    |(raw P j x).1 i - (raw P j y).1 i| ≤
    |(read P m j x).1 i - (read P l j y).1 i| := by
  rcases lt_trichotomy ((raw P j x).1 i) ((raw P j y).1 i) with h|e|h
  · have ht := ((raw_bounds P j x).1 i).1.trans_lt h
    rw [abs_of_neg (sub_neg.mpr h), read_kept P hB hy hj' i ht]
    apply le_trans _ (neg_le_abs _)
    linarith only [read_le_raw P m j x i]
  · rw [e, sub_self, abs_zero]
    exact abs_nonneg _
  · have ht := ((raw_bounds P j y).1 i).1.trans_lt h
    rw [abs_of_pos (sub_pos.mpr h), read_kept P hB hx hj i ht]
    apply le_trans _ (le_abs_self _)
    linarith only [read_le_raw P l j y i]

end Collar

lemma read_res_sep (P : Path d B L J) (hB : 2 ≤ B) (hx : x ≤ B^m) (hy : y ≤ B^l)
    (hj : j < m) (hj' : j < l) (hr : x % B^j = y % B^j)
    (hn : x % B^(j+1) ≠ y % B^(j+1)) :
    (∃ i, 1/(4*L : ℝ) ≤ |(read P m (j+1) x).1 i - (read P l (j+1) y).1 i|) ∨
    1/(4*J : ℝ) ≤ |(read P m (j+1) x).2 - (read P l (j+1) y).2| := by
  rcases raw_sep P (by omega) hr hn with ⟨i,hi⟩ | h
  · exact Or.inl ⟨i, hi.trans (Collar.read_diff P hB hx hy hj hj' i)⟩
  · exact Or.inr h

end HTRange.A
