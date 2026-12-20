import Gap.ABase
import Gap.APower
import Gap.GMoment

/-! An integrated even moment bounds the Haar detail of the terminal power. -/
noncomputable section
namespace Gap
open MeasureTheory
open scoped InnerProductSpace

private lemma moment_point {P : Op} (hs : ∀ x y, ⟪P x,y⟫_ℝ = ⟪x,P y⟫_ℝ)
    (c : ℝ) {k m : ℕ} (hk : 0 < k) (hm : k ≤ m) (y z : H) :
    ⟪((c • P)^(2*m+1)) y,z⟫_ℝ ^ 2 ≤
      c^(2*k) * ⟪(P^(2*k)) z,z⟫_ℝ * ‖y + ((c • P)^(2*m)) y‖^2 := by
  have hc : ∀ x y, ⟪(c • P) x,y⟫_ℝ = ⟪x,(c • P) y⟫_ℝ := by
    intro x y
    rw [smul_apply, smul_apply,
      real_inner_smul_left, real_inner_smul_right, hs]
  have he : ‖((c • P)^k) z‖^2 = c^(2*k) * ⟪(P^(2*k)) z,z⟫_ℝ := by
    rw [← power_half hc, smul_pow, smul_apply,
      real_inner_smul_right, real_inner_comm]
  have hb : |⟪((c • P)^(2*m+1)) y,z⟫_ℝ| ≤
      ‖((c • P)^k) z‖ * ‖y + ((c • P)^(2*m)) y‖ := by
    conv_lhs =>
      rw [show 2*m+1 = k+(2*m+1-k) by omega, pow_add, mul_apply_eq_comp,
        power_swap hc, real_inner_comm]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      (power_max hc m y (2*m+1-k) (by omega)) (norm_nonneg _))
  simpa only [sq_abs, mul_pow, he] using pow_le_pow_left₀ (abs_nonneg _) hb 2

/-- Move k powers to the Haar vector and integrate the pointwise estimate. -/
theorem A_moment {P : Op} (hs : ∀ x y, ⟪P x,y⟫_ℝ = ⟪x,P y⟫_ℝ)
    {c N : ℝ} (hN : 0 < N) {k m : ℕ} (hk : 0 < k) (hm : k ≤ m) (y : H) :
    C N (((c • P)^(2*m+1)) y) (((c • P)^(2*m+1)) y) ≤
      c^(2*k) * ATrace P N (2*k) * ‖y + ((c • P)^(2*m)) y‖^2 := by
  let a := c^(2*k) * ‖y + ((c • P)^(2*m)) y‖^2
  let w := ((c • P)^(2*m+1)) y
  have hi : (∫ u, cut u * ⟪w,haarℓ N u⟫_ℝ * ⟪w,haarℓ N u⟫_ℝ) ≤
      ∫ u, a * (cut u * ⟪(P^(2*k)) (haarℓ N u),haarℓ N u⟫_ℝ) := by
    apply integral_mono (C_integrable hN w w) ((C_moment_integrable hN _).const_mul a)
    intro u
    have hu : 0 ≤ cut u := le_max_left _ _
    dsimp only
    rw [mul_assoc, ← pow_two]
    refine (mul_le_mul_of_nonneg_left (moment_point hs c hk hm y (haarℓ N u)) hu).trans_eq ?_
    unfold a
    ac_rfl
  rw [integral_const_mul] at hi
  refine (mul_le_mul_of_nonneg_left hi hN.le).trans_eq ?_
  unfold a ATrace
  ac_rfl

end Gap
