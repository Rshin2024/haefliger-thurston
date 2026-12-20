import MotionDisplacement

/-! Make the mixed time-space perturbation small by one global time
dilation. No smallness of its value is required. -/
noncomputable section
namespace HaefligerThurston.Motion
open Rapid Filter Real Set Metric ThinArray ThinArray.Internal
open scoped ContDiff RealInnerProductSpace
variable {I E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : I → E → F} {u : I → E → E} {a : Weight I} {n : ℕ} {b c : ℝ}

open ContinuousLinearMap

lemma slow_exists (v : Bounded u) (d : ∀ i x, ‖fderiv ℝ (u i) x‖≤1/8) :
    ∃ b : ℝ, 1≤b ∧ ∀ i x, ‖fderiv ℝ (slow b (u i)) x‖ ≤ 1/2 := by
  obtain ⟨C,hC,F⟩ := gradient
  obtain ⟨D,hD,G⟩ := (wide_bound v).value
  let b := 1+8*C*D
  have lb : 1≤b := le_add_of_nonneg_right (by positivity)
  have hb : 0<b := zero_lt_one.trans_le lb
  have k : C*b⁻¹*D ≤ 1/8 := by
    rw [mul_right_comm,←div_eq_mul_inv,div_le_iff₀ hb]
    unfold b;linarith
  refine ⟨b,lb,?_⟩
  intro i x
  rw [slow,fderiv_smul ((clock_smooth E b).differentiable (by simp) _)
    (((wide_bound v).smooth i).differentiable (by simp) _)]
  apply opNorm_le_bound _ (by norm_num)
  intro z
  rw [add_apply,smul_apply,ContinuousLinearMap.smulRight_apply]
  apply (norm_add_le ..).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs]
  have f : |clock E b x|≤1 :=
    (abs_of_nonneg (smoothTransition.nonneg _)).trans_le (smoothTransition.le_one _)
  have y := mul_le_mul f ((fderiv ℝ (wide (u i)) x).le_of_opNorm_le (wide_first v d i x) z)
    (norm_nonneg _) zero_le_one
  have h := mul_le_mul ((fderiv ℝ (clock E b) x).le_of_opNorm_le (clock_small lb F x) z)
    (G i x) (norm_nonneg _) (by positivity)
  have t := mul_le_mul_of_nonneg_right k (norm_nonneg z)
  linarith only [t,h,y,norm_nonneg z]

lemma slow_apply (i : I) (x : ℝ × E) :
    x + slow b (u i) x = (x.1,x.2 + smoothTransition (b⁻¹ * x.1) • u i x.2) := by
  apply Prod.ext
  · change x.1 + smoothTransition (b⁻¹*x.1) • (0:ℝ) = x.1
    rw [smul_zero,add_zero]
  · rfl

end HaefligerThurston.Motion
