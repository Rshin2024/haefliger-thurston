import Orbit.SBase
import Disproof.RScale

/-! # Averaging a reciprocal bound over the large dyadic bands -/
namespace HTOrbit.S

/-- Bound the truncated tail by a universal reciprocal envelope before
multiplying by B. This also covers B = 0 and y = 0. -/
theorem lac {n : ℕ} (hn : 0 < n) {B y : ℝ} (hB : 0 ≤ B) (hy : 0 ≤ y)
    (f : Fin n → ℝ) (hf : ∀ k, |f k| * (band n k.val * y) ≤ B) :
    avg (fun k => if 1 ≤ band n k.val * y then |f k| else 0) ≤ (4*B)/(n : ℝ) := by
  let t (k : Fin n) := band n k.val * y
  let g (k : Fin n) := if 1 ≤ t k then 1 / t k else 0
  have ht (k : Fin n) : 0 ≤ t k := by unfold t band wh; positivity
  have hs (k : Fin n) : (2:ℝ)^k.val * (wh n ^ 10 * y) = t k := by
    unfold t band wh
    ring
  have hl (k : Fin n) : |g k| * t k ≤ 1 := by
    unfold g
    split
    · next h =>
      have hp := zero_lt_one.trans_le h
      rw [abs_of_pos (one_div_pos.mpr hp), div_mul_cancel₀ _ hp.ne']
    · rw [abs_zero, zero_mul]
      exact zero_le_one
  have hg : (∑ k, g k) ≤ 4 * 1 := by
    refine (le_abs_self _).trans (HTNegative.r_lac_sum n (wh n ^ 10 * y) 1
      (by unfold wh; positivity) le_rfl g ?_ (fun k => by rw [hs]; exact hl k))
    intro k
    rw [hs, one_mul]
    by_cases h : 1 ≤ t k
    · exact (le_mul_of_one_le_right (abs_nonneg _) h).trans ((hl k).trans h)
    · rw [show g k = 0 from ite_eq_right h, abs_zero]
      exact ht k
  have hb (k : Fin n) : (if 1 ≤ t k then |f k| else 0) ≤ g k * B := by
    unfold g
    split
    · next h =>
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (zero_lt_one.trans_le h)]
      exact hf k
    · rw [zero_mul]
  rw [avg, Fintype.card_fin]
  apply div_le_div_of_nonneg_right _ (by exact_mod_cast hn.le)
  refine (Finset.sum_le_sum (s := Finset.univ) (fun k _ => hb k)).trans ?_
  rw [← Finset.sum_mul]
  rw [mul_one] at hg
  exact mul_le_mul_of_nonneg_right hg hB

end HTOrbit.S
