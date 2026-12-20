import Orbit.AInput
import Orbit.ARieszDefs

/-! # The common limit measure and its countable action
The scalar density at the identity gives the size of the detected tensor.
All statements that use derivative or tie identities may hold almost everywhere. -/
noncomputable section
namespace HTOrbit.R
open MeasureTheory Filter
open scoped ENNReal Topology

variable {d : Shape} {G Y : Type} [Group G] [TopologicalSpace Y] [MeasurableSpace Y]
    {μ : Measure Y}

structure World (d : Shape) (G : Type) [Group G] (Y : Type)
    [TopologicalSpace Y] [MeasurableSpace Y] (μ : Measure Y) where
  T : G → Y → Y
  T_one : ∀ y, T 1 y = y
  T_mul : ∀ g h y, T (g*h) y = T g (T h y)
  T_cont : ∀ g, Continuous (T g)
  A : G → Y → Matrix d
  A_cont : ∀ g, Continuous (A g)
  A_pos : ∀ g, ∀ᵐ y ∂μ, 0 < (A g y).det
  A_mul : ∀ g h, ∀ᵐ y ∂μ, A (g*h) y = A g (T h y) * A h y
  A_one : ∀ᵐ y ∂μ, A 1 y = 1
  A_bound : ∀ g, ∃ R : ℝ, 0 < R ∧ ∀ᵐ y ∂μ,
    ‖A g y‖ ≤ R ∧ (A g y).det ≤ R ∧ (A g y).det⁻¹ ≤ R
  change : ∀ g (f : Y → ℝ≥0∞), Measurable f →
    (∫⁻ y, ENNReal.ofReal (A g y).det * f (T g y) ∂μ) = ∫⁻ y, f y ∂μ
  tie : Y → G → G → Prop
  tie_meas : ∀ a b, MeasurableSet {y | tie y a b}
  tie_equiv : ∀ᵐ y ∂μ, Equivalence (tie y)
  tie_left : ∀ g a b, ∀ᵐ y ∂μ, tie y (g*a) (g*b) ↔ tie y a b
  tie_shift : ∀ g a b, ∀ᵐ y ∂μ, tie (T g y) a b ↔ tie y (a*g) (b*g)
  tie_T : ∀ a b, ∀ᵐ y ∂μ, tie y a b → T a y = T b y
  tie_A : ∀ a b, ∀ᵐ y ∂μ, tie y a b → A a y = A b y
  tag : G → G → C(Y,ℝ)
  tag_eq : ∀ a b, ∀ᵐ y ∂μ, (tie y a b → tag a b y = 1) ∧ (¬ tie y a b → tag a b y = 0)
  weight : G → C(Y,ℝ)
  bound : ∃ B : ℝ, 0 ≤ B ∧ ∀ a, ∀ᵐ y ∂μ, weight a y ≤ B
  b_bounds : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ 0 < μ {y | c ≤ weight 1 y} ∧ ∀ y, |weight 1 y| ≤ C

end HTOrbit.R
