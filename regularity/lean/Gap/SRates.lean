import Gap.SBase
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Power budgets for the three single-matrix trace estimates -/
namespace Gap.S
variable {N X : ℝ}

theorem rate_inputs (hX : 2^30 ≤ X) (hn : X^400 ≤ N) :
    Params N X (16*X^121/N) := by
  have hx : 1 ≤ X := (by norm_num : (1:ℝ) ≤ 2^30).trans hX
  have hN : 1 ≤ N := (one_le_pow₀ hx).trans hn
  have hnp := zero_lt_one.trans_le hN
  have hx0 := zero_lt_one.trans_le hx
  have h₂ : 256 ≤ X := (by norm_num : (256:ℝ) ≤ 2^30).trans hX
  have he := mul_div_cancel₀ (16 * X^121) hnp.ne'
  refine ⟨hx,hN,by positivity,?_,?_,?_⟩
  · rw [he]
    exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hx)

  · apply le_of_mul_le_mul_left _ hnp
    calc
      _ = 256 * X^123 := by field_simp; ring
      _ ≤ X * X^123 := mul_le_mul_of_nonneg_right h₂ (by positivity)
      _ = X^124 := (pow_succ' X 123).symm
      _ ≤ _ := by rw [mul_one]; exact (pow_le_pow_right₀ hx (by decide : 124 ≤ 400)).trans hn
  · apply le_of_mul_le_mul_left _ hnp
    calc
      _ = 256 * X^242 := by rw [← mul_assoc, ← sq, ← mul_pow, he]; ring
      _ ≤ X * X^242 := mul_le_mul_of_nonneg_right h₂ (by positivity)
      _ = X^243 := (pow_succ' X 242).symm
      _ ≤ _ := by rw [mul_one]; exact (pow_le_pow_right₀ hx (by decide : 243 ≤ 400)).trans hn

theorem rate_delta {A : Mat ℝ} (hX : 1 ≤ X) (hN : 1 ≤ N)
    (h : 1 / X^240 ≤ |A.delta|) :
    256*X^2 ≤ |A.delta| * (N*(16*X^121/N))^2 := by
  have hx0 := zero_lt_one.trans_le hX
  have hn0 := zero_lt_one.trans_le hN
  rw [mul_div_cancel₀ _ hn0.ne']
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (sq_nonneg _))
  exact le_of_eq (by field_simp; ring)

theorem rate_remainder (hX : 2^30 ≤ X) (hn : X^400 ≤ N) :
    let R := 16*X^121/N
    N * (4 * R * (160*X^3*R + 8704*X^5*N*R^2)) ≤ 1 / X^24 := by
  have hx : 1 ≤ X := (by norm_num : (1:ℝ) ≤ 2^30).trans hX
  have hx0 := zero_lt_one.trans_le hx
  have hnp : 0 < N := lt_of_lt_of_le (pow_pos hx0 _) hn
  dsimp only
  rw [le_div_iff₀ (by positivity : 0 < X^24)]
  apply le_of_mul_le_mul_left _ hnp
  calc
    _ = 163840 * X^269 + 142606336 * X^392 := by field_simp; ring
    _ ≤ 163840 * X^392 + 142606336 * X^392 :=
      add_le_add (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hx (by decide : 269 ≤ 392)) (by norm_num)) le_rfl
    _ ≤ X * X^392 := by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right ((by norm_num : (163840:ℝ) + 142606336 ≤ 2^30).trans hX)
        (by positivity)
    _ = X^393 := (pow_succ' X 392).symm
    _ ≤ N * 1 := by rw [mul_one]; exact (pow_le_pow_right₀ hx (by decide : 393 ≤ 400)).trans hn

theorem rate_trivial (hX : 2^30 ≤ X) (hn : N ≤ X^401) :
    84 * X * N ≤ X^403 := by
  have hx : 1 ≤ X := (by norm_num : (1:ℝ) ≤ 2^30).trans hX
  have hx0 := zero_lt_one.trans_le hx
  calc
    _ ≤ 84 * X * X^401 := mul_le_mul_of_nonneg_left hn (by positivity)
    _ = 84 * X^402 := by ring
    _ ≤ X * X^402 := mul_le_mul_of_nonneg_right
      ((by norm_num : (84:ℝ) ≤ 2^30).trans hX) (by positivity)
    _ = X^403 := (pow_succ' X 402).symm

theorem rate_coarse (hX : 2^30 ≤ X) (hn : N ≤ X^401) :
    4096 * X^2 * Real.sqrt N ≤ X^205 := by
  have hx : 1 ≤ X := (by norm_num : (1:ℝ) ≤ 2^30).trans hX
  have hx0 := zero_lt_one.trans_le hx
  have hs : Real.sqrt N ≤ X^201 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, hn.trans ?_⟩
    rw [← pow_mul]
    exact pow_le_pow_right₀ hx (by decide)
  calc
    _ ≤ 4096 * X^2 * X^201 := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = 4096 * X^203 := by ring
    _ ≤ X * X^203 := mul_le_mul_of_nonneg_right
      ((by norm_num : (4096:ℝ) ≤ 2^30).trans hX) (by positivity)
    _ = X^204 := (pow_succ' X 203).symm
    _ ≤ X^205 := pow_le_pow_right₀ hx (by decide)

end Gap.S
