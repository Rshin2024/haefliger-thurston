import Range.AParams

/-! # Scale estimates for the finite digit comparisons -/
noncomputable section
namespace HTRange.A.Params
variable {p n d B L J : ℕ} (s : Params p n d B L J)

lemma C_one : 1 ≤ s.C := by
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have hp : 0 ≤ (p:ℝ) := Nat.cast_nonneg _
  linarith only [s.bound,hn,hp]

lemma Cpos : 0 < s.C := zero_lt_one.trans_le s.C_one

lemma H_one : 1 ≤ s.H := by
  have h : (1:ℝ) ≤ 16^((3^p)^2 : ℕ) := one_le_pow₀ (by norm_num)
  exact le_trans (one_le_mul_of_one_le_of_one_le (by linarith only [s.C_one]) h) s.high

lemma qlt : s.q < 1 := by linarith only [s.small]

lemma σpos : 0 < s.σ := lt_of_lt_of_le (mul_pos (mul_pos (by norm_num) s.Cpos) s.pos) s.marker

include s in
lemma detect_le : detect p L ≤ 1 := by
  have h : 1 ≤ weightBase p := by
    unfold weightBase
    linarith only [Nat.cast_nonneg (α := ℝ) p]
  have hL : 2 ≤ (L:ℝ) := by exact_mod_cast s.hL
  have h1 : 1 ≤ weightBase p ^ p * L :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ h) (by linarith)
  unfold detect
  exact div_le_self zero_le_one h1

lemma budget : (2*s.C*s.q+s.σ) + s.σ/2 + (2*s.C*s.q+s.σ) ≤ detect p L := by
  linarith only [s.marker,s.clear,s.σpos]

lemma gap_budget : s.σ/2 + (2*s.C*s.q + 2*s.C*s.q) + s.σ*s.q ≤ s.σ := by
  linarith only [s.marker, mul_le_mul_of_nonneg_left s.small s.σpos.le]

lemma marker_cost : 2*s.C*s.q+s.σ ≤ 3*s.C := by
  linarith only [s.short,s.C_one,mul_le_mul_of_nonneg_left s.small s.Cpos.le]

end HTRange.A.Params
