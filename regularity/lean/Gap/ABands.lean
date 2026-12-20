import Gap.ABase
import Gap.AForm
import Gap.GEnergy
import Mathlib.Algebra.BigOperators.Intervals

/-! Positive low, band and residual forms for the interval energy. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Gap

private lemma dyad_pos (i : ℕ) : 0 < (2:ℝ)^i := pow_pos zero_lt_two i

theorem A_low_form (a : ℕ) : AForm (B ((2:ℝ)^a)) :=
  ⟨B_comm _, B_add_left _, B_smul_left _, B_nonneg (dyad_pos a)⟩

theorem A_high_form (a b : ℕ) : AForm (AHigh a b) where
  comm x y := Finset.sum_congr rfl (fun _ _ => C_comm _ x y)
  add x y z := by
    unfold AHigh
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun _ _ => C_add_left _ x y z)
  smul t x y := by
    unfold AHigh
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => C_smul_left _ t x y)
  pos x := Finset.sum_nonneg (fun i _ => C_nonneg (dyad_pos i) x)

theorem A_rest_form (b : ℕ) : AForm (ARest b) where
  comm x y := by
    unfold ARest
    rw [real_inner_comm, B_comm _ x y]
  add x y z := by
    unfold ARest
    rw [inner_add_left, B_add_left, add_sub_add_comm]
  smul t x y := by
    unfold ARest
    rw [real_inner_smul_left, B_smul_left, mul_sub]
  pos x := by
    rw [ARest, real_inner_self_eq_norm_sq]
    exact sub_nonneg.mpr (B_le (dyad_pos b) x)

private lemma A_high_eq {a b : ℕ} (hab : a ≤ b) (x y : H)
    (hx : ∀ᵐ t : ℝ, 3 < |t| → x t = 0) :
    AHigh a b x y = B ((2:ℝ)^b) x y - B ((2:ℝ)^a) x y := by
  refine Eq.trans ?_ (Finset.sum_Ico_sub (fun i => B ((2:ℝ)^i) x y) hab)
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_succ']
  exact C_eq (one_le_pow₀ one_le_two) x y hx

theorem A_split {a b : ℕ} (hab : a ≤ b) (x y : H)
    (hx : ∀ᵐ t : ℝ, 3 < |t| → x t = 0) :
    ⟪x,y⟫_ℝ = B ((2:ℝ)^a) x y + AHigh a b x y + ARest b x y := by
  rw [A_high_eq hab x y hx, ARest, add_comm (B _ _ _), sub_add_cancel,
    add_comm (B _ _ _), sub_add_cancel]

theorem A_high_le {a b : ℕ} (hab : a ≤ b) (x : H)
    (hx : ∀ᵐ t : ℝ, 3 < |t| → x t = 0) : AHigh a b x x ≤ ‖x‖ ^ 2 := by
  rw [A_high_eq hab x x hx]
  exact (sub_le_self _ (B_nonneg (dyad_pos a) x)).trans (B_le (dyad_pos b) x)

end Gap
