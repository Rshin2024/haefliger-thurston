import FactorSmooth
import FactorGain

/-!
# Probability realization of a compact scalar mollifier
-/

noncomputable section
namespace HaefligerThurston.Factor.Kernel
open MeasureTheory Set Metric Mean

abbrev Carrier (X : Type*) [NormedAddCommGroup X] := ↥(closedBall (0:X) (1/2))

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X)
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ρ : X → ℝ}

def law (ρ : X → ℝ) : Measure (Carrier X) :=
  (μ.comap Subtype.val).withDensity (fun v => ENNReal.ofReal (ρ v.val))

omit [NormedSpace ℝ X] in
lemma density (hc : Continuous ρ) (hn : ∀ x, 0 ≤ ρ x)
    (hk : ∀ x ∉ closedBall (0:X) (1/2), ρ x = 0) (g : X → E) :
    (∫ v : Carrier X, g v.val ∂law μ ρ) = ∫ v, ρ v • g v ∂μ := by
  have hm : Measurable (fun v : Carrier X => ENNReal.ofReal (ρ v.val)) :=
    (hc.measurable.comp measurable_subtype_coe).ennreal_ofReal
  rw [law, integral_withDensity_eq_integral_toReal_smul hm
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hn _)]
  rw [integral_subtype_comap measurableSet_closedBall (fun v => ρ v • g v)]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by rw [hk x hx, zero_smul])

omit [NormedSpace ℝ X] in
lemma law_probability (hc : Continuous ρ) (hn : ∀ x, 0 ≤ ρ x)
    (hk : ∀ x ∉ closedBall (0:X) (1/2), ρ x = 0) (hm : (∫ x, ρ x ∂μ) = 1) :
    IsProbabilityMeasure (law μ ρ) := by
  have h := density μ hc hn hk (fun _ => (1:ℝ))
  simp only [integral_const, smul_eq_mul, mul_one, hm, measureReal_def] at h
  exact ⟨(ENNReal.toReal_eq_one_iff _).mp h⟩

def displacement (N : ℝ) (v : Carrier X) := -(N⁻¹ • v.val)

omit [MeasurableSpace X] [BorelSpace X] in
lemma displacement_bound {N : ℝ} (hn : 0 < N) (v : Carrier X) :
    ‖displacement N v‖ ≤ 1/(2*N) := by
  have hv := v.property
  rw [mem_closedBall, dist_zero_right] at hv
  rw [displacement, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ N⁻¹)]
  apply (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ N⁻¹)).trans_eq
  field_simp

lemma reflected_eq_blur (hc : Continuous ρ) (hn : ∀ x, 0 ≤ ρ x)
    (hk : ∀ x ∉ closedBall (0:X) (1/2), ρ x = 0) (N : ℝ) (f : X → E) :
    avg (law μ ρ) (-displacement N) f = blur μ N ρ f := by
  funext x
  simp only [avg, Pi.neg_apply, displacement, neg_neg]
  exact density μ hc hn hk (fun v => f (x+N⁻¹ • v))

end HaefligerThurston.Factor.Kernel
