import Range.AParams
import Mathlib.Tactic.FieldSimp

/-! A shared scalar retains the first differing base-J reading.
The later terms consume less than its separation margin. -/
noncomputable section
namespace HTRange.A.DigitVector

variable {p n d B L J : ℕ}

def ratio (p J : ℕ) : ℝ := (weightBase p * J)⁻¹

def weighted (J : ℕ) (v : Fin p → ℝ) : ℝ :=
  ∑ i, ratio p J ^ i.val * v i

lemma ratio_pos (s : Params p n d B L J) : 0 < ratio p J := by
  have h : 0 < J := lt_of_lt_of_le (by decide : 0 < 2) s.hJ
  unfold ratio weightBase
  positivity

lemma ratio_le (s : Params p n d B L J) : ratio p J ≤ 1 := by
  have h : (2:ℝ) ≤ J := by exact_mod_cast s.hJ
  have ht : 1 ≤ weightBase p := by unfold weightBase; linarith [Nat.cast_nonneg (α:=ℝ) p]
  exact inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le ht (by linarith))

lemma private_cost (s : Params p n d B L J) : detect p L ≤ 1 / (4 * L : ℝ) := by
  have hl : 0 < L := lt_of_lt_of_le (by decide : 0 < 2) s.hL
  have ht : 4 ≤ weightBase p := by unfold weightBase; linarith [Nat.cast_nonneg (α:=ℝ) p]
  have hp : weightBase p ≤ weightBase p ^ p := le_self_pow₀ (by linarith) s.hp.ne'
  exact one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_right (ht.trans hp) (Nat.cast_nonneg L))

lemma weighted_sub (J : ℕ) (v w : Fin p → ℝ) :
    weighted J v - weighted J w = weighted J (v-w) := by
  simp only [weighted, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

lemma weighted_bound (s : Params p n d B L J) {v : Fin p → ℝ} {R : ℝ}
    (hv : ∀ i, |v i| ≤ R) : |weighted J v| ≤ (p:ℝ) * R := by
  unfold weighted
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ : Fin p, R := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul, abs_of_nonneg (pow_nonneg (ratio_pos s).le _)]
      exact (mul_le_of_le_one_left (abs_nonneg _)
        (pow_le_one₀ (ratio_pos s).le (ratio_le s))).trans (hv i)
    _ = _ := by simp

private lemma ratio_margin (s : Params p n d B L J) :
    (2*(p:ℝ)+1) * ratio p J ≤ 1/(4*J : ℝ) := by
  have h : (0:ℝ) < J := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) s.hJ)
  unfold ratio weightBase
  field_simp
  linarith [Nat.cast_nonneg (α:=ℝ) p]

private lemma weighted_tail (s : Params p n d B L J) (v : Fin p → ℝ) (i : Fin p)
    (hz : ∀ j, j < i → v j = 0) (hb : ∀ j, |v j| ≤ 2) :
    |∑ j ∈ Finset.univ.erase i, ratio p J ^ j.val * v j| ≤
      p * (2 * ratio p J ^ (i.val+1)) := by
  have hr := ratio_pos s
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ ∈ Finset.univ.erase i, 2 * ratio p J ^ (i.val+1) := by
      apply Finset.sum_le_sum
      intro j hj
      rcases lt_or_gt_of_ne (Finset.mem_erase.mp hj).1 with h | h
      · rw [hz _ h, mul_zero, abs_zero]
        positivity
      · rw [abs_mul, abs_of_nonneg (pow_nonneg hr.le _), mul_comm]
        exact mul_le_mul (hb j)
          (pow_le_pow_of_le_one hr.le (ratio_le s) (Nat.succ_le_of_lt h))
          (pow_nonneg hr.le _) (by norm_num)
    _ ≤ ∑ _ : Fin p, 2 * ratio p J ^ (i.val+1) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (by intros; positivity)
    _ = _ := by simp

lemma weighted_gap (s : Params p n d B L J) (v : Fin p → ℝ) (i : Fin p)
    (hz : ∀ j, j < i → v j = 0) (hb : ∀ j, |v j| ≤ 2)
    (hi : 1/(4*J : ℝ) ≤ |v i|) : detect p L ≤ |weighted J v| := by
  have hr := ratio_pos s
  have hcost : detect p L = ratio p J ^ p := by
    rw [detect, s.radix, Nat.cast_pow, one_div, ← mul_pow, ratio, inv_pow]
  have hmore : detect p L ≤ ratio p J ^ (i.val+1) := by
    rw [hcost]
    exact pow_le_pow_of_le_one hr.le (ratio_le s) i.isLt
  have hmain : (2*(p:ℝ)+1) * ratio p J ^ (i.val+1) ≤ |ratio p J ^ i.val * v i| := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg hr.le _), pow_succ,
      mul_left_comm (2*(p:ℝ)+1)]
    exact mul_le_mul_of_nonneg_left ((ratio_margin s).trans hi) (pow_nonneg hr.le _)
  have hsum : |ratio p J ^ i.val * v i| ≤ |weighted J v| + p * (2 * ratio p J ^ (i.val+1)) := by
    have he : ratio p J ^ i.val * v i = weighted J v -
        ∑ j ∈ Finset.univ.erase i, ratio p J ^ j.val * v j := by
      unfold weighted
      exact eq_sub_of_add_eq ((add_comm _ _).trans
        (Finset.sum_erase_add Finset.univ (fun j : Fin p => ratio p J ^ j.val * v j)
          (Finset.mem_univ i)))
    rw [he]
    exact (abs_sub _ _).trans (add_le_add le_rfl (weighted_tail s v i hz hb))
  linarith only [hmore,hmain,hsum]

end HTRange.A.DigitVector
