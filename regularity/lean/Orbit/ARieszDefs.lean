import Orbit.Base
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Order.Filter.Ultrafilter.Basic

/-! The empirical scalar tests and their coefficient functions on the limiting mark space. -/
noncomputable section
namespace HTOrbit
open MeasureTheory Filter
open scoped Topology

variable {d : Shape} {G Y : Type} [TopologicalSpace Y] [MeasurableSpace Y]

/-- Data for one fixed probe color. The weight is the diagonal Gram density. -/
structure ATest (μ : Measure Y) (tie : Y → G → G → Prop)
    (u : Ultrafilter ℕ) (U : G → C(Y,ℝ) → Weight d) where
  tag : G → G → C(Y,ℝ)
  weight : G → C(Y,ℝ)
  bound : ∃ B : ℝ, 0 ≤ B ∧ ∀ a, ∀ᵐ y ∂μ, weight a y ≤ B
  equiv : ∀ᵐ y ∂μ, Equivalence (tie y)
  tag_eq : ∀ a b, ∀ᵐ y ∂μ, (tie y a b → tag a b y = 1) ∧ (¬ tie y a b → tag a b y = 0)
  stable : ∀ a W, signal (U a W)
  add : ∀ a W V, U a (W + V) = U a W + U a V
  smul : ∀ a (r : ℝ) W, U a (r • W) = r • U a W
  gram : ∀ a b W V, Tendsto (fun m => ∫ x, U a W m x * U b V m x)
    u.toFilter (𝓝 (∫ y, weight a y * tag a b y * W y * V y ∂μ))

/-- Data for one scalar signal and one probe color. -/
structure ARiesz (μ : Measure Y) (tie : Y → G → G → Prop)
    (u : Ultrafilter ℕ) (U : G → C(Y,ℝ) → Weight d) (D : Weight d) where
  V : G → Y → ℝ
  meas : ∀ a, Measurable (V a)
  mem : ∀ a, MemLp (V a) 2 μ
  pair : ∀ a W, Tendsto (fun m => ∫ x, D m x * U a W m x)
    u.toFilter (𝓝 (∫ y, V a y * W y ∂μ))
  tied : ∀ a b, ∀ᵐ y ∂μ, tie y a b → V a y = V b y
  energy : ∃ w : Y → ℝ, Integrable w μ ∧ ∀ᵐ y ∂μ, ∀ S : Finset G,
    (∀ a ∈ S, ∀ b ∈ S, tie y a b → a = b) →
      (∑ a ∈ S, (V a y)^2) ≤ w y

end HTOrbit
