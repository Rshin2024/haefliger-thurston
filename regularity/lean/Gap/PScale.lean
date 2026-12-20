import Gap.Targets

/-! The weighted cost of one denominator layer in the near-trace sum. -/
namespace Gap.P

theorem layer_cost {X Q D : ℝ} (hx : 2 ≤ X) (hq : X^800 ≤ Q) (hd : 0 < D) (hdq : D ≤ Q) :
    X / (Q*D) * (X^450 * D + D^2 / X^24) ≤ 2 / X^23 := by
  have hx1 : 1 ≤ X := one_le_two.trans hx
  have hx0 : 0 < X := zero_lt_one.trans_le hx1
  have hQD : 0 < Q * D := mul_pos (hd.trans_le hdq) hd
  have h23 : 0 < X^23 := pow_pos hx0 _
  rw [mul_add, show (2 : ℝ) = 1 + 1 from one_add_one_eq_two.symm, add_div]
  apply add_le_add
  · rw [div_mul_eq_mul_div, div_le_div_iff₀ hQD h23, one_mul]
    calc
      X * (X^450 * D) * X^23 = X^(450+1+23) * D := by
        rw [pow_add X (450+1) 23, pow_succ X 450]
        ac_rfl
      _ ≤ Q * D := mul_le_mul_of_nonneg_right
        ((pow_le_pow_right₀ hx1 (by decide : 450+1+23 ≤ 800)).trans hq) hd.le
  · rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hQD (pow_pos hx0 24)) h23, one_mul]
    calc
      X * D^2 * X^23 = D * D * X^24 := by
        rw [sq, pow_succ X 23]
        ac_rfl
      _ ≤ Q * D * X^24 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hdq hd.le) (pow_nonneg hx0.le _)

end Gap.P
