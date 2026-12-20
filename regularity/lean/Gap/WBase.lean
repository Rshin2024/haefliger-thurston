import Gap.Base

/-! # One-variable finite-test input to the coordinatewise construction -/
noncomputable section
namespace Gap
open MeasureTheory

def realAverage {I : Type} [Fintype I] (A : I → Mat ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  avg fun i => |(A i).den x|⁻¹ * f ((A i).mob x)

structure ScalarData (δ e : ℝ) where
  I : Type
  [fin : Fintype I]
  [ne : Nonempty I]
  A : I → Mat ℝ
  det : ∀ i, (A i).det = 1
  near : ∀ i, (A i).Near δ
  J : Type
  [jf : Fintype J]
  u : J → ℝ → ℝ
  meas : ∀ j, Measurable (u j)
  bound : ∀ j, ∃ C : ℝ, ∀ x, |u j x| ≤ C
  int : ∀ f : ℝ → ℝ, Continuous f → (∀ x, 3 < |x| → f x = 0) →
    Integrable (fun x => (realAverage A f x)^2)
  norm : ∀ f : ℝ → ℝ, Continuous f → (∀ x, 3 < |x| → f x = 0) →
    (∫ x, (realAverage A f x)^2) ≤ ∫ x, f x ^ 2
  gap : ∀ f : ℝ → ℝ, Continuous f → (∀ x, 3 < |x| → f x = 0) →
    (∫ x, (realAverage A f x)^2) ≤
      e^2 * (∫ x, f x ^ 2) + ∑ j, (∫ x, u j x * f x)^2
  bessel : ∀ f : ℝ → ℝ, Continuous f → (∀ x, 3 < |x| → f x = 0) →
    (∑ j, (∫ x, u j x * f x)^2) ≤ 2 * (∫ x, f x ^ 2)

attribute [instance] ScalarData.fin ScalarData.ne ScalarData.jf

def ScalarCriterion : Prop :=
  ∀ δ e : ℝ, 0 < δ → 0 < e → Nonempty (ScalarData δ e)

end Gap
