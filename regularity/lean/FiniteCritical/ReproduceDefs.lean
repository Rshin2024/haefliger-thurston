import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Local reproducing smoothing operators at all positive scales -/

noncomputable section
namespace Critical.Reproduce

open MeasureTheory Metric
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]

/-- Linear on continuous input fields. For nonpositive scales no assertion
is made. All constants are independent of the field and of the scale. -/
structure Kernel (μ : Measure E) (r : ℕ) where
  S : ℝ → (E → E) → E → E
  C : ℝ
  one_le : 1 ≤ C
  smooth : ∀ {s : ℝ} {f : E → E}, 0 < s → Continuous f → ContDiff ℝ ∞ (S s f)
  add : ∀ {s : ℝ} {f g : E → E}, 0 < s → Continuous f → Continuous g →
    S s (f+g) = S s f + S s g
  smul : ∀ {s : ℝ} {f : E → E}, 0 < s → Continuous f → ∀ c : ℝ,
    S s (c • f) = c • S s f
  sub : ∀ {s : ℝ} {f g : E → E}, 0 < s → Continuous f → Continuous g →
    S s (f-g) = S s f - S s g
  local_eq : ∀ {s : ℝ} {f g : E → E}, 0 < s → Continuous f → Continuous g →
    ∀ x, Set.EqOn f g (ball x s) → S s f x = S s g x
  reproduce : ∀ {s : ℝ} {f : E → E}, 0 < s → ContDiff ℝ ∞ f →
    (∀ x, iteratedFDeriv ℝ (r+1) f x = 0) → S s f = f
  estimate : ∀ {s : ℝ} {f : E → E} {k : ℕ}, 0 < s → Continuous f → k ≤ r →
    ∀ x, ‖iteratedFDeriv ℝ k (S s f) x‖ ≤
      C * (s^k)⁻¹ / μ.real (ball x s) * ∫ y in ball x s, ‖f y‖ ∂μ

end Critical.Reproduce
