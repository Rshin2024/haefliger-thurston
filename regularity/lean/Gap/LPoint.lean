import Gap.LData
import Mathlib.Tactic.Ring

/-! Uniform control of squared scalar measurements on the compact interval. -/

namespace Gap.Local
open scoped InnerProductSpace

theorem uniform_square (v : ℝ → H) (hv : Continuous v) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ K, ∀ u ∈ K, ‖v t - v u‖ ≤ δ →
      ∀ x : H, |⟪x,v t⟫_ℝ ^ 2 - ⟪x,v u⟫_ℝ ^ 2| ≤ ε * ‖x‖^2 := by
  obtain ⟨M,hM⟩ := (isCompact_Icc : IsCompact K).exists_bound_of_continuousOn hv.continuousOn
  let C := max 1 (M+M)
  have hc : 0 < C := zero_lt_one.trans_le (le_max_left ..)
  refine ⟨ε / C,div_pos hε hc,?_⟩
  intro t ht u hu hd x
  have hs : ‖v t + v u‖ ≤ C :=
    (norm_add_le _ _).trans ((add_le_add (hM t ht) (hM u hu)).trans (le_max_right ..))
  rw [sq_sub_sq,abs_mul,← inner_add_right,← inner_sub_right]
  have h₁ := (abs_real_inner_le_norm x (v t + v u)).trans
    (mul_le_mul_of_nonneg_left hs (norm_nonneg _))
  have h₂ := (abs_real_inner_le_norm x (v t - v u)).trans
    (mul_le_mul_of_nonneg_left hd (norm_nonneg _))
  refine (mul_le_mul h₁ h₂ (abs_nonneg _) (mul_nonneg (norm_nonneg _) hc.le)).trans_eq ?_
  calc
    _ = (C * (ε / C)) * ‖x‖^2 := by ring
    _ = _ := by rw [mul_div_cancel₀ _ hc.ne']

end Gap.Local
