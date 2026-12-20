import Peak.Base

/-! Pointwise bounds for the first and second angular moments. -/
namespace Peak

private theorem s_weight_aux (d : Shape) {k : ℕ} (hk : k ≤ d.p) (hkn : k * d.d ≤ d.n)
    {t z : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (hz : 0 ≤ z) :
    t ^ (d.p - k) * z ^ (k * d.d) ≤ t ^ d.p + z ^ d.n := by
  have hpow : z ^ (k * d.d) = (z ^ d.d) ^ k := by
    rw [Nat.mul_comm, pow_mul]
  rcases le_total z 1 with hz' | hz'
  · rw [hpow]
    rcases le_total (z ^ d.d) t with h | h
    · calc
        _ ≤ t ^ (d.p - k) * t ^ k :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pow_nonneg hz _) h _) (pow_nonneg ht _)
        _ = t ^ d.p := by rw [← pow_add, Nat.sub_add_cancel hk]
        _ ≤ _ := le_add_of_nonneg_right (pow_nonneg hz _)
    · calc
        _ ≤ (z ^ d.d) ^ (d.p - k) * (z ^ d.d) ^ k :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht h _) (pow_nonneg (pow_nonneg hz _) _)
        _ = z ^ (d.p * d.d) := by
          rw [← pow_add, Nat.sub_add_cancel hk, ← pow_mul, Nat.mul_comm]
        _ ≤ z ^ d.n := pow_le_pow_of_le_one hz hz' d.hi
        _ ≤ _ := le_add_of_nonneg_left (pow_nonneg ht _)
  · calc
      _ ≤ z ^ (k * d.d) :=
        mul_le_of_le_one_left (pow_nonneg hz _) (pow_le_one₀ ht ht')
      _ ≤ z ^ d.n := pow_le_pow_right₀ hz' hkn
      _ ≤ _ := le_add_of_nonneg_left (pow_nonneg ht _)

theorem s_weight_first (d : Shape) {t z : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (hz : 0 ≤ z) :
    t ^ (d.p - 1) * z ^ d.d ≤ t ^ d.p + z ^ d.n := by
  have hp : 1 ≤ d.p := (by decide : 1 ≤ 2).trans d.hp
  have hn : 1 * d.d ≤ d.n := (Nat.mul_le_mul_right d.d (by decide : 1 ≤ 2)).trans d.lo
  simpa only [one_mul] using s_weight_aux d hp hn ht ht' hz

theorem s_weight_second (d : Shape) {t z : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (hz : 0 ≤ z) :
    t ^ (d.p - 2) * z ^ (2 * d.d) ≤ t ^ d.p + z ^ d.n :=
  s_weight_aux d d.hp d.lo ht ht' hz

end Peak
