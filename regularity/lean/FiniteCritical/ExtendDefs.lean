import FiniteCritical.Control
import FiniteCritical.OverlapGrid
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Interface for the concentration step of the reduction. -/
namespace Critical.Extend
open Metric Equiv MeasureTheory Critical.Overlap

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X]

/-- Uniform constants are fixed before the requested exceptional volume. -/
def Prepared (μ : Measure X) (r : ℕ) : Prop :=
  ∀ C : ℝ, 1 ≤ C → ∃ B : ℝ, 1 ≤ B ∧
    ∀ d : ℝ, 0 < d → ∃ δ ε₀ : ℝ, 0 < δ ∧ 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ D : Perm X, Small r (1/2) (C*ε) D →
        (∫ x, ‖iteratedFDeriv ℝ r ((D : X → X)-id) x‖^2 ∂μ) ≤ 4*(δ*ε)^2 →
        ∃ (E : Set X) (G H : Perm X), IsOpen E ∧ E ⊆ closedBall 0 (5/8) ∧
          μ E ≤ ENNReal.ofReal d ∧ D = G*H ∧ Small r 1 (ε/8) G ∧
          Small r 1 (B*ε) H ∧ Flat E ((H : X → X)-id) r (B*ε)

end Critical.Extend
