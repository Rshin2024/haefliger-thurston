import FiniteCritical.Control
import FiniteCritical.WordCore
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Public interface for the reduction through equation (7). -/
noncomputable section
namespace Critical.Launch
open Equiv MeasureTheory

/-- The upper constant is uniform in the requested integral gain. All remaining
choices are fixed before ε and the input permutation. -/
def Ready (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    (μ : Measure E) (r : ℕ) : Prop :=
  ∃ C₁ : ℝ, 1 ≤ C₁ ∧ ∀ δ : ℝ, 0 < δ →
    ∃ (R C e : ℝ) (F : List (Perm E)) (m : ℕ), 1 ≤ R ∧ 1 ≤ C ∧ 0 < e ∧
      (∀ x ∈ F, Actor R x) ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ e → ∀ Y : Perm E, Small r 1 ε Y →
        ∃ D : Perm E, Small r (1/2) (C₁*ε) D ∧
          (∫ x, ‖iteratedFDeriv ℝ r ((D : E → E) - id) x‖^2 ∂μ) ≤ 4*(δ*ε)^2 ∧
          Word.Rep (Small r R (C*ε)) F m (Y * D⁻¹)

end Critical.Launch
