import Gap.RTrace

/-! Summing the fixed-trace bounds and absorbing the two arithmetic losses.
The terms linear in the denominator include all zero off-diagonal products.
Only the terms quadratic in the denominator need a negative power of X. -/

noncomputable section
namespace Gap.R

private theorem absorb {X D : ℝ} (hx : 10 ≤ X) (hd : 1 ≤ D) :
    X ^ 409 * D + X * (1 + D / X ^ 240) * (X ^ 407 + X ^ 211 * D) ≤
      X ^ 450 * D + D ^ 2 / X ^ 24 := by
  have hX : 1 ≤ X := by linarith only [hx]
  have hx0 := zero_lt_one.trans_le hX
  have hd0 := zero_le_one.trans hd
  have linear (k : ℕ) (hk : k ≤ 409) : X ^ k * D ≤ X ^ 409 * D :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hX hk) hd0
  have c : X ^ 408 ≤ X ^ 409 * D :=
    (le_mul_of_one_le_right (pow_nonneg hx0.le 408) hd).trans (linear 408 (by decide))
  have big : 4 ≤ X ^ 41 :=
    (show (4 : ℝ) ≤ 10 by norm_num).trans
      (hx.trans (le_self_pow₀ hX (by decide : 41 ≠ 0)))
  calc
    _ = (X ^ 409 * D + X ^ 408 + X ^ 212 * D + X ^ 168 * D) + D ^ 2 / X ^ 28 := by
      field_simp
      ring
    _ ≤ 4 * (X ^ 409 * D) + D ^ 2 / X ^ 24 := by
      apply add_le_add
      · linarith only [c, linear 212 (by decide), linear 168 (by decide)]
      · exact div_le_div_of_nonneg_left (sq_nonneg D) (pow_pos hx0 24)
          (pow_le_pow_right₀ hX (by decide : 24 ≤ 28))
    _ ≤ X ^ 41 * (X ^ 409 * D) + D ^ 2 / X ^ 24 :=
      add_le_add (mul_le_mul_of_nonneg_right big (by positivity)) le_rfl
    _ = _ := by ring

/-- Separate the zero products before summing over the two short trace intervals. -/
theorem aggregate {X N : ℝ} {D : ℕ} (hX : 10 ≤ X) (hd : 1 ≤ D)
    (zero : ∀ S : Finset (Mat ℤ), (∀ Z ∈ S, Good X D Z ∧ Z.b * Z.c = 0) →
      ∑ Z ∈ S, |trc N (Z.normalize D)| ≤ X ^ 409 * D)
    (fixed : ∀ (t : ℤ) (S : Finset (Mat ℤ)),
      (∀ Z ∈ S, Good X D Z ∧ Z.b * Z.c ≠ 0 ∧ Z.tr = t) →
      ∑ Z ∈ S, |trc N (Z.normalize D)| ≤ X ^ 407 + X ^ 211 * D)
    (S : Finset (Mat ℤ)) (hg : ∀ Z ∈ S, Good X D Z) :
    ∑ Z ∈ S, |trc N (Z.normalize D)| ≤ X ^ 450 * D + (D : ℝ) ^ 2 / X ^ 24 := by
  obtain ⟨T, hT, card⟩ := trace_set hX hd
  let U := S.filter (fun Z => ¬ Z.b * Z.c = 0)
  have tag (Z : Mat ℤ) (hZ : Z ∈ U) : Good X D Z ∧ Z.b * Z.c ≠ 0 := by
    obtain ⟨h, h'⟩ := Finset.mem_filter.mp hZ
    exact ⟨hg Z h, h'⟩
  have maps : ∀ Z ∈ U, Z.tr ∈ T := fun Z hZ => hT Z (tag Z hZ).1
  rw [← Finset.sum_filter_add_sum_filter_not S (fun Z => Z.b * Z.c = 0)]
  refine le_trans (add_le_add (zero _ ?_) ?_) (absorb hX (by exact_mod_cast hd))
  · intro Z hZ
    exact ⟨hg Z (Finset.mem_filter.mp hZ).1, (Finset.mem_filter.mp hZ).2⟩
  · calc
      _ = ∑ t ∈ T, ∑ Z ∈ U with Z.tr = t, |trc N (Z.normalize D)| :=
        (Finset.sum_fiberwise_of_maps_to (g := Mat.tr) maps _).symm
      _ ≤ ∑ _t ∈ T, (X ^ 407 + X ^ 211 * D) := by
        refine Finset.sum_le_sum fun t _ => fixed t _ ?_
        intro Z hZ
        obtain ⟨h, ht⟩ := Finset.mem_filter.mp hZ
        exact ⟨(tag Z h).1, (tag Z h).2, ht⟩
      _ = (T.card : ℝ) * (X ^ 407 + X ^ 211 * D) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right card (by positivity)

end Gap.R
