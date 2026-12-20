import Orbit.RData

/-! A point belongs to the common set when all matrix, tie, energy and
column identities hold there with the previously chosen witnesses. -/
noncomputable section
namespace HTOrbit.R
open MeasureTheory

variable {d : Shape} {G Y : Type} [Group G] [TopologicalSpace Y] [MeasurableSpace Y]
    {μ : Measure Y} {W : World d G Y μ} {F : Fin d.p → G} {flatG : G → Prop}

structure Laws (R : RData W F flatG) (L : G → ℝ)
    (w : G → Fin d.p → Ind d → Y → ℝ) (y : Y) : Prop where
  A_pos : ∀ g, 0 < (W.A g y).det
  A_mul : ∀ g h, W.A (g*h) y = W.A g (W.T h y) * W.A h y
  A_one : W.A 1 y = 1
  A_bound : ∀ g, ‖W.A g y‖ ≤ L g ∧ (W.A g y).det ≤ L g ∧ (W.A g y).det⁻¹ ≤ L g
  tie_equiv : Equivalence (W.tie y)
  tie_left : ∀ g a b, W.tie y (g*a) (g*b) ↔ W.tie y a b
  tie_shift : ∀ g a b, W.tie (W.T g y) a b ↔ W.tie y (a*g) (b*g)
  tie_T : ∀ {a b}, W.tie y a b → W.T a y = W.T b y
  tie_A : ∀ {a b}, W.tie y a b → W.A a y = W.A b y
  V_tie : ∀ g i {a b}, W.tie y a b → R.V g i y a = R.V g i y b
  V_mul : ∀ g h i a, R.V (g*h) i y a =
    R.V h i y a + pull (W.A h y) (R.V g i (W.T h y) (a*h⁻¹))
  V_flat : ∀ g, flatG g → ∀ i a, R.V g i y a = 0
  energy : ∀ g i j (S : Finset G), (∀ a ∈ S, ∀ b ∈ S, W.tie y a b → a = b) →
    (∑ a ∈ S, (R.V g i y a j)^2) ≤ w g i j y
  hit : ∀ i j a, i = j → W.tie y a 1 → R.V (F i) j y a = W.weight 1 y • axis i
  miss : ∀ i j a, ¬ (i = j ∧ W.tie y a 1) → R.V (F i) j y a = 0

end HTOrbit.R
