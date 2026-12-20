import Pair.MxWeak
import Mathlib.MeasureTheory.Integral.Prod

/-! Tensor the mark distribution with the fixed frequency law. -/
noncomputable section
namespace HTPair.Mx
open MeasureTheory Filter Metric
open scoped Topology

/-- Averaging a continuous test over the compact frequency window gives a
continuous test on the original mark space. -/
theorem weak_prod {d : Shape} {Y : Type} [TopologicalSpace Y] [CompactSpace Y]
    [T2Space Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    {N : ℕ → ℕ} {R : ℝ} {marks : ℕ → ℕ → E d → Y} {μ : Measure Y} [IsFiniteMeasure μ]
    (hw : ∀ W : C(Y,ℝ), Tendsto (fun m => avg fun k : Fin (N m) =>
      ∫ x in closedBall (0 : E d) R, W (marks m k.val x)) (hyperfilter ℕ).toFilter
      (𝓝 (∫ y, W y ∂μ)))
    (W : C(Y × Freq d,ℝ)) :
    Tendsto (fun m => avg fun k : Fin (N m) =>
      ∫ x in closedBall (0 : E d) R, ∫ q, W (marks m k.val x, q) ∂law d)
      (hyperfilter ℕ).toFilter (𝓝 (∫ y, W y ∂μ.prod (law d))) := by
  have hc : Continuous (fun y => ∫ q, W (y, q) ∂law d) := by
    simpa only [Measure.restrict_univ] using
      (continuous_parametric_integral_of_continuous (μ := law d)
        (f := fun y q => W (y, q)) W.continuous isCompact_univ)
  have hi : Integrable W (μ.prod (law d)) :=
    W.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace W)
  rw [integral_prod W hi]
  exact hw ⟨_, hc⟩

end HTPair.Mx
