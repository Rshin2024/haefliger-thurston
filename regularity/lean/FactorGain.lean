import FactorByParts
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Differentiating the mollifier

Arbitrary ordered directional derivatives commute with the integral.
Together with the integration-by-parts bound this gives the precise
power N^j on each j-th derivative of the smoothed field.
-/

noncomputable section
namespace HaefligerThurston.Factor.Kernel
open MeasureTheory Set
open scoped ContDiff

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma derivatives_support {f : X → E} (hk : HasCompactSupport f) (t : List X) :
    HasCompactSupport (derivatives t f) := by
  induction t with
  | nil => exact hk
  | cons v t ih => exact dir_support ih v

variable [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [μ.IsAddHaarMeasure] {ρ : X → ℝ} {f : X → E}

omit [FiniteDimensional ℝ X] in
lemma dir_blur (N : ℝ) (hρ : Continuous ρ) (hk : HasCompactSupport ρ)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (v : X) :
    dir v (blur μ N ρ f) = blur μ N ρ (dir v f) := by
  let F := fun x w => ρ w • f (x+N⁻¹ • w)
  let G := fun x w => ρ w • fderiv ℝ f (x+N⁻¹ • w)
  have hd := hf.continuous_fderiv (by simp)
  have hfc := hf.continuous
  obtain ⟨C,hC⟩ := (hc.fderiv ℝ).exists_bound_of_continuous hd
  have hI (x : X) : Integrable (F x) μ := by
    unfold F
    exact Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (HasCompactSupport.intro hk.isCompact (by
        intro w hw
        have hz : ρ w = 0 := by
          by_contra hn
          exact hw (subset_tsupport ρ hn)
        rw [hz, zero_smul]))
  have hG (x : X) : Integrable (G x) μ := by
    unfold G
    exact Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (HasCompactSupport.intro hk.isCompact (by
        intro w hw
        have hz : ρ w = 0 := by
          by_contra hn
          exact hw (subset_tsupport ρ hn)
        rw [hz, zero_smul]))
  have hdiff (x w : X) : HasFDerivAt (fun y => F y w) (G x w) x := by
    have ha : HasFDerivAt (fun y => y + N⁻¹ • w) (ContinuousLinearMap.id ℝ X) x :=
      (hasFDerivAt_id x).add_const _
    have hh := ((hf.differentiable (by simp) _).hasFDerivAt).comp x ha
    rw [ContinuousLinearMap.comp_id] at hh
    exact hh.const_smul (ρ w)
  have hB (w x : X) : ‖G x w‖ ≤ ‖ρ w‖ * C := by
    unfold G
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
  funext x
  have hi : Integrable (fun w => ‖ρ w‖ * C) μ :=
    (hρ.integrable_of_hasCompactSupport hk).norm.mul_const C
  have hh := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := F) (F' := G) (bound := fun w => ‖ρ w‖*C) (x₀ := x)
    (s := univ) Filter.univ_mem (Filter.Eventually.of_forall fun y => (hI y).1)
    (hI x) (hG x).1 (Filter.Eventually.of_forall fun w y _ => hB w y) hi
    (Filter.Eventually.of_forall fun w y _ => hdiff y w)
  change fderiv ℝ (fun y => ∫ w, F y w ∂μ) x v = _
  rw [hh.fderiv, ContinuousLinearMap.integral_apply (hG x)]
  rfl

omit [FiniteDimensional ℝ X] in
lemma commute_derivatives (N : ℝ) (hρ : Continuous ρ) (hk : HasCompactSupport ρ)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (t : List X) :
    derivatives t (blur μ N ρ f) = blur μ N ρ (derivatives t f) := by
  induction t with
  | nil => rfl
  | cons v t ih =>
    rw [derivatives, ih, dir_blur μ N hρ hk (derivatives_cont hf t) (derivatives_support hc t)]
    rfl

/-- One constant for all scales and inputs. The ordered list specifies
the derivative, including any repeated coordinate directions. -/
theorem smoothing_gain (hρ : ContDiff ℝ ∞ ρ) (hk : HasCompactSupport ρ) (t : List X) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℝ), 0 < N → ∀ f : X → E, ContDiff ℝ ∞ f →
      HasCompactSupport f →
      Real.sqrt (∫ x, ‖derivatives t (blur μ N ρ f) x‖^2 ∂μ) ≤
        C * N^t.length * Real.sqrt (∫ x, ‖f x‖^2 ∂μ) := by
  refine ⟨Real.sqrt (kernelCost μ (transfer t ρ)), Real.sqrt_nonneg _, ?_⟩
  intro N hn f hf hc
  rw [commute_derivatives μ N hρ.continuous hk hf hc t]
  exact derivative_gain μ hn hρ hk hf hc t

end HaefligerThurston.Factor.Kernel
