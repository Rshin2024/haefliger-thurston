import Gap.ABase
import Gap.AForm
import Gap.APower

/-! Finite resolution estimates for one input. The power used in the
dense test may depend on the terminal resolution. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Gap

/-- For `A = c • P`, control its norm through the first average,
the accumulated Haar moments, and the truncation error. -/
theorem A_finite {A : Op} (hs : ∀ x y, ⟪A x,y⟫_ℝ = ⟪x,A y⟫_ℝ)
    {c : ℝ} (hc : 0 ≤ c) (hp : ∀ x, ‖A x‖ ≤ c * ‖x‖)
    (a b : ℕ) (x : H) (hl : AForm (B ((2:ℝ)^a))) (hh : AForm (AHigh a b))
    (hr : AForm (ARest b))
    (hbl : ∀ w, B ((2:ℝ)^a) w w ≤ ‖w‖^2)
    (hbh : AHigh a b x x ≤ ‖x‖^2)
    (hbr : ∀ w, ARest b w w ≤ ‖w‖^2)
    (he : ∀ w, ⟪x,w⟫_ℝ = B ((2:ℝ)^a) x w + AHigh a b x w + ARest b x w)
    {m : ℕ} (hm : 0 < m)
    (hw : ∀ y, AHigh a b ((A^(2*m+1)) y) ((A^(2*m+1)) y) ≤ ‖y + (A^(2*m)) y‖^2) :
    ‖A x‖ ≤ 2 * ‖x‖ + c * Real.sqrt (B ((2:ℝ)^a) x x) + c * Real.sqrt (ARest b x x) := by
  refine power_test hs m (by positivity) ?_
  intro y
  let z := y + (A^(2*m)) y
  let w := (A^(2*m+1)) y
  have hz₁ : ‖A y‖ ≤ ‖z‖ := by
    simpa only [pow_one] using power_max hs m y 1 (by omega)
  have hwz : ‖w‖ ≤ c * ‖z‖ := by
    dsimp only [w]
    rw [pow_succ', mul_apply_eq_comp]
    exact (hp _).trans (mul_le_mul_of_nonneg_left (power_max hs m y (2*m) le_rfl) hc)
  have e : ⟪A x,z⟫_ℝ =
      ⟪x,A y⟫_ℝ + (B ((2:ℝ)^a) x w + AHigh a b x w + ARest b x w) := by
    rw [← he w, inner_add_right, hs, hs]
    simp only [w, pow_succ' A (2*m), mul_apply_eq_comp]
  have ht : |⟪x,A y⟫_ℝ| ≤ ‖x‖ * ‖z‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hz₁ (norm_nonneg _))
  have hsqrt {v : ℝ} {u : H} (h : v ≤ ‖u‖^2) : Real.sqrt v ≤ ‖u‖ := by
    simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt h
  have l : |B ((2:ℝ)^a) x w| ≤ Real.sqrt (B ((2:ℝ)^a) x x) * (c * ‖z‖) :=
    (hl.bound x w).trans
      (mul_le_mul_of_nonneg_left ((hsqrt (hbl w)).trans hwz) (Real.sqrt_nonneg _))
  have h : |AHigh a b x w| ≤ ‖x‖ * ‖z‖ :=
    (hh.bound x w).trans (mul_le_mul (hsqrt hbh) (hsqrt (hw y))
      (Real.sqrt_nonneg _) (norm_nonneg _))
  have r : |ARest b x w| ≤ Real.sqrt (ARest b x x) * (c * ‖z‖) :=
    (hr.bound x w).trans
      (mul_le_mul_of_nonneg_left ((hsqrt (hbr w)).trans hwz) (Real.sqrt_nonneg _))
  change |⟪A x,z⟫_ℝ| ≤ _ * ‖z‖
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add ht
    ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add l h)) r))).trans ?_)
  apply le_of_eq
  ring

end Gap
