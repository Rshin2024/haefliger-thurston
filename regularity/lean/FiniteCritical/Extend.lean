import FiniteCritical.ExtendActive
import FiniteCritical.CoverBad

/-!
# Concentration of the large derivatives

Theorem prepared realizes the full concentration interface. The exceptional
set, both compact permutations and the exterior jets are constructed from
the order-r integral estimate and the initial C^r size bound.
-/

namespace Critical.Extend
open MeasureTheory

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [Nontrivial X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [μ.IsAddHaarMeasure] {r : ℕ}

theorem prepared (hr : 1 ≤ r) : Prepared μ r := by
  apply from_bad_sets μ hr
  intro a d ha hd
  obtain ⟨δ,hδ,h⟩ := Cover.exists_bad_threshold μ ha hd
  exact ⟨δ,hδ,fun ε he _ hf ho hs => h ε he hf ho hs⟩

end Critical.Extend
