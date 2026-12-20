import Peak.Base

/-! Alternating cancellation of products in the cup differential. -/

namespace Peak.A
open Finset

theorem cup_telescope {n : ℕ} (l r : Fin n → ℝ) :
    (∑ j : Fin (n+2), (-1:ℝ)^j.val * ∏ i : Fin n,
      (if j.val ≤ i.val then r i else if j.val = i.val+1 then l i + r i else l i)) = 0 := by
  let P (j : ℕ) : ℝ := (-1:ℝ)^j * ∏ i : Fin n, if j ≤ i.val then r i else l i
  let W (j : ℕ) : ℝ := (-1:ℝ)^j * ∏ i : Fin n,
    if j ≤ i.val then r i else if j = i.val+1 then l i + r i else l i
  have first : W 0 = P 0 := by simp [P, W]
  have last : W (n+1) = -P n := by
    have hl (i : Fin n) : ¬n ≤ i.val := by omega
    have hr (i : Fin n) : ¬n+1 ≤ i.val := by omega
    have he (i : Fin n) : n+1 ≠ i.val+1 := by omega
    simp only [W, P, hl, hr, he, ite_false, pow_succ, mul_neg_one, neg_mul]
  have interior (j : Fin n) : W (j.val+1) = P (j.val+1) - P j.val := by
    let t : ℝ := ∏ i ∈ univ.erase j, if j.val ≤ i.val then r i else l i
    have hW : W (j.val+1) = (-1:ℝ)^(j.val+1) * (t * (l j + r j)) := by
      unfold W
      rw [← prod_erase_mul univ _ (mem_univ j), ite_eq_right (by omega : ¬j.val+1 ≤ j.val),
        ite_eq_left rfl]
      congr 2
      apply prod_congr rfl
      intro i hi
      have hne := (mem_erase.mp hi).1
      split_ifs <;> first | rfl | omega
    have hL : P (j.val+1) = (-1:ℝ)^(j.val+1) * (t * l j) := by
      unfold P
      rw [← prod_erase_mul univ _ (mem_univ j), ite_eq_right (by omega : ¬j.val+1 ≤ j.val)]
      congr 2
      apply prod_congr rfl
      intro i hi
      have hne := (mem_erase.mp hi).1
      split_ifs <;> first | rfl | omega
    have hR : P j.val = (-1:ℝ)^j.val * (t * r j) := by
      unfold P
      rw [← prod_erase_mul univ _ (mem_univ j), ite_eq_left le_rfl]
    rw [hW, hL, hR, mul_add, mul_add, pow_succ, mul_neg_one, neg_mul, neg_mul, sub_eq_add_neg]
  have middle : (∑ j : Fin n, W (j.val+1)) = P n - P 0 := by
    rw [← sum_range_sub P n, ← Fin.sum_univ_eq_sum_range (fun i => P (i+1) - P i) n]
    exact sum_congr rfl fun j _ => interior j
  change (∑ j : Fin (n+2), W j.val) = 0
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp only [Fin.val_zero, Fin.val_succ, Fin.val_castSucc, Fin.val_last, first, last,
    middle, ← add_assoc, add_sub_cancel, add_neg_cancel]

end Peak.A
