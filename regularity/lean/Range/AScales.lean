import Range.AParams

/-! # Integer scales for the separated chart grid

The auxiliary integer T separates the marker from both the slot radius and
the last detectable digit. Taking J = 2 * (T^2)^d gives the exact rate. -/

noncomputable section
namespace HTRange.A

theorem params_exists {p n d : ℕ} (hp : 0 < p) (hd : 0 < d) (hn : p*d < n) :
    ∃ B L J : ℕ, Nonempty (Params p n d B L J) := by
  let C := 100 * ((n : ℝ) + p + 1)
  let H := 10 * C * 16 ^ ((3 ^ p)^2 : ℕ)
  obtain ⟨T, ht⟩ := exists_nat_gt (max 8 (max (16 * H)
    (max (16 * C) (4 * weightBase p ^ p))))
  rw [max_lt_iff, max_lt_iff, max_lt_iff] at ht
  obtain ⟨ht8, htH, htC, htA⟩ := ht
  have hT1 : (1 : ℝ) ≤ T := (by norm_num : (1 : ℝ) ≤ 8).trans ht8.le
  have hT : (0 : ℝ) < T := zero_lt_one.trans_le hT1
  have hTn : 0 < T := by exact_mod_cast hT
  let J := 2 * (T^2)^d
  let L := J^p
  let B := L^d * J
  have hJ : 2 ≤ J := Nat.le_mul_of_pos_right 2 (by positivity)
  have hL : 2 ≤ L := by
    calc
      2 ≤ J := hJ
      _ = J^1 := (pow_one J).symm
      _ ≤ J^p := Nat.pow_le_pow_right (by omega) hp
  have hB : 4 ≤ B := by
    have hLd : 2 ≤ L^d := by
      calc
        2 ≤ L := hL
        _ = L^1 := (pow_one L).symm
        _ ≤ L^d := Nat.pow_le_pow_right (by omega) hd
    exact Nat.mul_le_mul hLd hJ
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hL0 : (0 : ℝ) < L := zero_lt_one.trans_le hL1
  let q := 1 / ((T : ℝ)^2 * L)
  let σ := 1 / ((T : ℝ) * L)
  have hq : 0 < q := by unfold q; positivity
  have hσ : σ = (T : ℝ) * q := by
    unfold q σ
    field_simp
  have hs : σ ≤ 1/8 := by
    apply one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 8)
    exact ht8.le.trans (le_mul_of_one_le_right hT.le hL1)
  refine ⟨B, L, J, ⟨⟨q, σ, C, H, hp, hd, hn, hB, hL, hJ, rfl, rfl, hq,
    ?_, ?_, le_rfl, le_rfl, ?_, ?_, hs, ?_⟩⟩⟩
  · have hqs : q ≤ σ := hσ.symm ▸ le_mul_of_one_le_left hq.le hT1
    exact hqs.trans (hs.trans (by norm_num))
  · have hj : (J : ℝ) = 2 * ((T : ℝ)^2)^d := by simp [J]
    have hb : (B : ℝ) = (L : ℝ)^d * J := by simp [B]
    unfold q
    rw [hb, hj, div_pow, one_pow, mul_pow]
    field_simp
  · rw [hσ]
    linarith only [mul_lt_mul_of_pos_right htH hq]
  · rw [hσ]
    exact mul_le_mul_of_nonneg_right htC.le hq.le
  · have hA : 0 < weightBase p ^ p := by unfold weightBase; positivity
    unfold σ detect
    rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (mul_pos hT hL0) (mul_pos hA hL0),
      ← mul_assoc, one_mul]
    exact mul_le_mul_of_nonneg_right htA.le hL0.le

end HTRange.A
