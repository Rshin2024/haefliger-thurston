import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.MetricSpace.ThickenedIndicator
import Mathlib.Topology.Metrizable.Urysohn

open MeasureTheory Filter TopologicalSpace
open scoped Topology NNReal

namespace HTOrbit

/-- Continuous test integrals determine an integrable real function almost everywhere. -/
theorem A_unique {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure Y} [IsFiniteMeasure μ] {f g : Y → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ)
    (h : ∀ W : C(Y, ℝ), (∫ y, f y * W y ∂μ) = ∫ y, g y * W y ∂μ) :
    f =ᵐ[μ] g := by
  suffices H : f - g =ᵐ[μ] 0 by
    filter_upwards [H] with y hy
    exact sub_eq_zero.mp hy
  apply ae_eq_zero_of_forall_setIntegral_isClosed_eq_zero (hf.sub hg)
  intro S hS
  let : PseudoMetricSpace Y := TopologicalSpace.pseudoMetrizableSpacePseudoMetric Y
  let δ : ℕ → ℝ := fun n ↦ 1 / (n + 1 : ℝ)
  have hδ : ∀ n, 0 < δ n := fun _ ↦ Nat.one_div_pos_of_nat
  let W : ℕ → C(Y, ℝ) := fun n ↦
    ⟨fun y ↦ thickenedIndicator (hδ n) S y,
      continuous_induced_dom.comp (thickenedIndicator (hδ n) S).continuous⟩
  have lim (u : Y → ℝ) (hu : Integrable u μ) :
      Tendsto (fun n ↦ ∫ y, u y * W n y ∂μ) atTop (𝓝 (∫ y in S, u y ∂μ)) := by
    rw [← integral_indicator hS.measurableSet]
    apply tendsto_integral_of_dominated_convergence (fun y ↦ ‖u y‖)
    · exact fun n ↦ hu.aestronglyMeasurable.mul (W n).continuous.aestronglyMeasurable
    · exact hu.norm
    · intro n
      filter_upwards with y
      rw [norm_mul]
      apply mul_le_of_le_one_right (norm_nonneg _)
      change ‖(thickenedIndicator (hδ n) S y : ℝ)‖ ≤ 1
      rw [Real.norm_eq_abs, NNReal.abs_eq]
      exact_mod_cast thickenedIndicator_le_one (hδ n) S y
    · filter_upwards with y
      have ht := tendsto_pi_nhds.1 (thickenedIndicator_tendsto_indicator_closure
        hδ tendsto_one_div_add_atTop_nhds_zero_nat S) y
      rw [hS.closure_eq] at ht
      have ht' := (NNReal.tendsto_coe.2 ht).const_mul (u y)
      by_cases hy : y ∈ S <;> simpa [W, hy] using ht'
  have lf := lim f hf
  simp_rw [h] at lf
  change (∫ y in S, f y - g y ∂μ) = 0
  rw [integral_sub hf.integrableOn hg.integrableOn, tendsto_nhds_unique lf (lim g hg), sub_self]

end HTOrbit
