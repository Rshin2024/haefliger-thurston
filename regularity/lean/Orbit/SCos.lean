import Orbit.SBase
import Disproof.RGeo

/-! # Cancellation along one coordinate of the frequency grid -/
namespace HTOrbit.S

theorem cos_bound {m : ℕ} [NeZero m] {a b : ℝ} (hb : |b| ≤ (m : ℝ)) :
    |avg (fun l : Fin m => Real.cos (a + (l.val : ℝ) * (b / (m : ℝ))))| * |b| ≤ 8 := by
  have hm : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hs : |b / (m : ℝ)| ≤ 1 := by
    rw [abs_div, abs_of_pos hm, div_le_iff₀ hm, one_mul]
    exact hb
  have h := HTNegative.r_cos_avg_bound m a (b / (m : ℝ)) hs
  rw [abs_div, abs_of_pos hm] at h
  rw [avg, Fintype.card_fin, abs_div, abs_of_pos hm, div_mul_eq_mul_div, mul_div_assoc]
  exact h

theorem avg_mul_bound {α : Type} [Fintype α] [Nonempty α] {f : α → ℝ} {k B : ℝ}
    (hk : 0 ≤ k) (h : ∀ a, |f a| * k ≤ B) : |avg f| * k ≤ B := by
  have hc : 0 < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [avg, abs_div, abs_of_pos hc, div_mul_eq_mul_div, div_le_iff₀ hc]
  calc
    _ ≤ (∑ a, |f a|) * k := mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hk
    _ ≤ ∑ _a : α, B := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun a _ => h a
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

end HTOrbit.S
