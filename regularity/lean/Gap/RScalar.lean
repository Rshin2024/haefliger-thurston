import Gap.RBase

/-! Recover integer entry bounds and rescale the two pointwise trace estimates. -/
namespace Gap.R

variable {X N : ℝ} {D : ℕ} {Z : Mat ℤ}

private theorem den_pos (hd : 1 ≤ D) : 0 < (D : ℝ) := by
  exact_mod_cast (show 0 < D from hd)

private theorem det_one (h : Good X D Z) (hd : 1 ≤ D) : (Z.normalize D).det = 1 := by
  have hz : (Z.a : ℝ) * Z.d - Z.b * Z.c = (D : ℝ)^2 := by
    have e := congrArg (fun z : ℤ => (z : ℝ)) h.1
    simpa only [Mat.det, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_natCast] using e
  simp only [Mat.det, Mat.normalize]
  rw [div_mul_div_comm, div_mul_div_comm, ← sub_div, hz, ← sq,
    div_self (pow_ne_zero 2 (den_pos hd).ne')]

theorem Good.entries (h : Good X D Z) (hd : 1 ≤ D) :
    |(Z.a : ℝ)| ≤ X * D ∧ |(Z.b : ℝ)| ≤ X * D ∧
      |(Z.c : ℝ)| ≤ X * D ∧ |(Z.d : ℝ)| ≤ X * D := by
  simpa only [Mat.Bound, Mat.normalize, abs_div, abs_of_pos (den_pos hd),
    div_le_iff₀ (den_pos hd)] using h.2.1

theorem Good.trivial (h : Good X D Z) (hd : 1 ≤ D) (hs : Scalar X N) :
    |trc N (Z.normalize D)| ≤ X^403 :=
  (hs _ (det_one h hd) h.2.1).1

theorem Good.coarse (h : Good X D Z) (hd : 1 ≤ D) (hs : Scalar X N)
    (hne : Z.a ≠ Z.d) :
    |trc N (Z.normalize D)| ≤ (X^205 * Real.sqrt D) / Real.sqrt ((Z.a - Z.d).natAbs : ℝ) := by
  have hdiff : (Z.normalize D).a ≠ (Z.normalize D).d := by
    change (Z.a : ℝ) / D ≠ (Z.d : ℝ) / D
    exact mt (div_left_inj' (den_pos hd).ne').mp (by exact_mod_cast hne)
  refine ((hs _ (det_one h hd) h.2.1).2 hdiff).trans_eq ?_
  simp only [Mat.normalize, Nat.cast_natAbs, Int.cast_abs, Int.cast_sub]
  rw [← sub_div, abs_div, abs_of_pos (den_pos hd), Real.sqrt_div (abs_nonneg _),
    div_div_eq_mul_div]

theorem Good.bc (h : Good X D Z) (hd : 1 ≤ D) (hX : 10 ≤ X) (hD : (D : ℝ) ≤ X^801) :
    |((Z.b * Z.c : ℤ) : ℝ)| ≤ X^1604 := by
  have hx : 0 ≤ X := (by norm_num : (0 : ℝ) ≤ 10).trans hX
  have he : X * D ≤ X^802 := by
    rw [show 802 = 801+1 from rfl, pow_succ']
    exact mul_le_mul_of_nonneg_left hD hx
  obtain ⟨_, hb, hc, _⟩ := h.entries hd
  rw [Int.cast_mul, abs_mul, show 1604 = 802 + 802 from rfl, pow_add]
  exact mul_le_mul (hb.trans he) (hc.trans he) (abs_nonneg _) (pow_nonneg hx _)

theorem Good.gap (h : Good X D Z) (hd : 1 ≤ D) :
    ((Z.a - Z.d).natAbs : ℝ) ≤ 2 * X * D := by
  obtain ⟨ha, _, _, hz⟩ := h.entries hd
  rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub, mul_assoc, two_mul]
  exact (abs_sub _ _).trans (add_le_add ha hz)

end Gap.R
