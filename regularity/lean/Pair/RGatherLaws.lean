import Pair.RBase

/-! The spatial identities used by Dynamics, with one matrix bound chosen
for each group element on the original measure space. -/
noncomputable section
namespace HTPair.R
open MeasureTheory

variable {d : Shape} {G Y : Type} [Group G] [TopologicalSpace Y] [MeasurableSpace Y]
    {μ : Measure Y}

structure Laws (W : World d G Y μ) (L : G → ℝ) (y : Y) : Prop where
  A_pos : ∀ g, 0 < (W.A g y).det
  A_mul : ∀ g h, W.A (g*h) y = W.A g (W.T h y) * W.A h y
  A_one : W.A 1 y = 1
  A_bound : ∀ g, ‖W.A g y‖ ≤ L g ∧ (W.A g y).det ≤ L g ∧ (W.A g y).det⁻¹ ≤ L g
  tie_equiv : Equivalence (W.tie y)
  tie_left : ∀ g a b, W.tie y (g*a) (g*b) ↔ W.tie y a b
  tie_shift : ∀ g a b, W.tie (W.T g y) a b ↔ W.tie y (a*g) (b*g)
  tie_T : ∀ {a b}, W.tie y a b → W.T a y = W.T b y
  tie_A : ∀ {a b}, W.tie y a b → W.A a y = W.A b y

end HTPair.R
