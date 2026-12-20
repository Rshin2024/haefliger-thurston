import Orbit.WBase
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Closed conditions on the observed marks pass to the limiting measure. -/
noncomputable section
namespace HTOrbit.Mx
open MeasureTheory Filter Metric TopologicalSpace
open scoped Topology

theorem of_weak {d : Shape} {Y : Type} [TopologicalSpace Y] [CompactSpace Y]
    [T2Space Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    {N : ℕ → ℕ} {R : ℝ} {marks : ℕ → ℕ → E d → Y} {μ : Measure Y} [IsFiniteMeasure μ]
    (hw : ∀ W : C(Y,ℝ), Tendsto (fun m => avg fun k : Fin (N m) =>
      ∫ x in closedBall (0 : E d) R, W (marks m k.val x)) (hyperfilter ℕ).toFilter
      (𝓝 (∫ y, W y ∂μ)))
    {s : Set Y} (hs : IsClosed s) (h : ∀ m k x, marks m k x ∈ s) :
    ∀ᵐ y ∂μ, y ∈ s := by
  let _ : MetricSpace Y := metrizableSpaceMetric Y
  have hne : s.Nonempty := ⟨_, h 0 0 0⟩
  let W : C(Y,ℝ) := ⟨fun y => infDist y s, continuous_infDist_pt s⟩
  have hz (m k : ℕ) (x : E d) : W (marks m k x) = 0 := infDist_zero_of_mem (h m k x)
  have hi : (∫ y, W y ∂μ) = 0 := by
    apply tendsto_nhds_unique (hw W)
    simpa only [avg, hz, integral_zero, Finset.sum_const_zero, zero_div] using
      (tendsto_const_nhds (x := (0 : ℝ)) (f := (hyperfilter ℕ).toFilter))
  have hint : Integrable W μ :=
    W.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace W)
  have hae := (integral_eq_zero_iff_of_nonneg (fun _ => infDist_nonneg) hint).mp hi
  exact hae.mono fun y hy => (hs.mem_iff_infDist_zero hne).mpr hy

end HTOrbit.Mx
