import Orbit.RBase

/-! # Simultaneous coefficients on the original finite measure space -/
noncomputable section
namespace HTOrbit.R
open MeasureTheory Filter
open scoped ENNReal Topology

variable {d : Shape} {G Y : Type} [Group G] [TopologicalSpace Y] [MeasurableSpace Y]
    {μ : Measure Y}

structure RData (W : World d G Y μ) (F : Fin d.p → G) (flatG : G → Prop) where
  V : G → Fin d.p → Y → G → Tensor d
  V_meas : ∀ g i a j, Measurable (fun y => V g i y a j)
  V_tie : ∀ g i a b, ∀ᵐ y ∂μ, W.tie y a b → V g i y a = V g i y b
  V_mul : ∀ g h i a, ∀ᵐ y ∂μ, V (g*h) i y a =
    V h i y a + pull (W.A h y) (V g i (W.T h y) (a*h⁻¹))
  V_flat : ∀ g, flatG g → ∀ i a, ∀ᵐ y ∂μ, V g i y a = 0
  energy : ∀ g i j, ∃ w : Y → ℝ, Integrable w μ ∧ ∀ᵐ y ∂μ, ∀ S : Finset G,
    (∀ a ∈ S, ∀ b ∈ S, W.tie y a b → a = b) →
      (∑ a ∈ S, (V g i y a j)^2) ≤ w y
  hit : ∀ i j a, ∀ᵐ y ∂μ, i = j → W.tie y a 1 → V (F i) j y a = W.weight 1 y • axis i
  miss : ∀ i j a, ∀ᵐ y ∂μ, ¬ (i = j ∧ W.tie y a 1) → V (F i) j y a = 0

end HTOrbit.R
