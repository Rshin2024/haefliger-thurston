import Gap.Base

/-! Convert a count of words into a bound on the normalized mass of one outcome. -/
namespace Gap.F

theorem prob {p j k v m : ℕ} {c X : ℝ} (hp : 0 < p) (hv : v ≤ j)
    (hc : 0 < c) (hc' : c ≤ 1) (hk : c * p ≤ (k : ℝ))
    (hX : (4 / c^2)^j ≤ X) (hm : m ≤ 2^(2*j) * k^(j-v)) :
    (m : ℝ) / (k : ℝ)^(2*j) ≤ X / ((p : ℝ)^j * (p : ℝ)^v) := by
  have hp' : 0 < (p : ℝ) := Nat.cast_pos.mpr hp
  have hk' : 0 < (k : ℝ) := (mul_pos hc hp').trans_le hk
  have hcount : (m : ℝ) ≤ 2^(2*j) * (k : ℝ)^(j-v) := by exact_mod_cast hm
  have split : (k : ℝ)^(2*j) = (k : ℝ)^(j+v) * (k : ℝ)^(j-v) := by
    rw [← pow_add, show j + v + (j - v) = 2*j by omega]
  have square : (2 : ℝ)^(2*j) = 4^j := by
    rw [pow_mul, show (2 : ℝ)^2 = 4 by norm_num]
  have denom : (c^2)^j * (p : ℝ)^(j+v) ≤ (k : ℝ)^(j+v) := by
    calc
      _ = c^(2*j) * (p : ℝ)^(j+v) := by rw [pow_mul]
      _ ≤ c^(j+v) * (p : ℝ)^(j+v) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hc.le hc' (by omega)) (by positivity)
      _ = (c * (p : ℝ))^(j+v) := (mul_pow _ _ _).symm
      _ ≤ _ := pow_le_pow_left₀ (mul_pos hc hp').le hk _
  calc
    _ ≤ 2^(2*j) * (k : ℝ)^(j-v) / (k : ℝ)^(2*j) :=
      div_le_div_of_nonneg_right hcount (by positivity)
    _ = 4^j / (k : ℝ)^(j+v) := by
      rw [split, square, mul_div_mul_right _ _ (pow_ne_zero _ hk'.ne')]
    _ ≤ 4^j / ((c^2)^j * (p : ℝ)^(j+v)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) denom
    _ = (4 / c^2)^j / ((p : ℝ)^j * (p : ℝ)^v) := by rw [div_pow, div_div, pow_add]
    _ ≤ _ := div_le_div_of_nonneg_right hX (by positivity)

end Gap.F
