import Pair.RBase

/-! # Tensor coefficients over the marked base with a terminal covector
All identities involving coefficients are imposed almost everywhere
on the product measure. -/
noncomputable section
namespace HTPair.R
open MeasureTheory

variable {d : Shape} {G Y : Type} [Group G] [TopologicalSpace Y] [MeasurableSpace Y]
    {μ : Measure Y}

structure RData (W : World d G Y μ) (F : Fin d.p → G) (flatG : G → Prop) where
  V : G → Fin d.p → (Y × Freq d) → G → Tensor d
  V_meas : ∀ g i a j, Measurable (fun x : Y × Freq d => V g i x a j)
  V_tie : ∀ g i a b, ∀ᵐ x ∂μ.prod (law d),
    W.tie x.1 a b → V g i x a = V g i x b
  V_mul : ∀ g h i a, ∀ᵐ x ∂μ.prod (law d), V (g*h) i x a =
    V h i x a + pull (W.A h x.1) (V g i (W.T h x.1, x.2) (a*h⁻¹))
  V_flat : ∀ g, flatG g → ∀ i a, ∀ᵐ x ∂μ.prod (law d), V g i x a = 0
  energy : ∀ g i j, ∃ w : Y × Freq d → ℝ, Integrable w (μ.prod (law d)) ∧
    ∀ᵐ x ∂μ.prod (law d), ∀ S : Finset G,
      (∀ a ∈ S, ∀ b ∈ S, W.tie x.1 a b → a = b) →
        (∑ a ∈ S, (V g i x a j)^2) ≤ w x
  hit : ∀ i j a, ∀ᵐ x ∂μ.prod (law d),
    i = j → W.tie x.1 a 1 → V (F i) j x a = W.weight 1 x.1 • power (unit d x.2)
  miss : ∀ i j a, ∀ᵐ x ∂μ.prod (law d),
    ¬ (i = j ∧ W.tie x.1 a 1) → V (F i) j x a = 0
  long : ∀ g i a, ∀ᵐ x ∂μ.prod (law d),
    Longitudinal (trans (W.A a x.1) x.2.val) (V g i x a)

end HTPair.R
