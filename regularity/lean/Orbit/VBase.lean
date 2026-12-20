import Orbit.Profile

/-! # A countable measured action with equivalent arrows -/

namespace HTOrbit.V
open MeasureTheory
open scoped ENNReal

structure Space (G : Type) [Group G] where
  X : Type
  [meas : MeasurableSpace X]
  μ : Measure X
  [sigma : SigmaFinite μ]
  T : G → X → X
  T_one : ∀ x, T 1 x = x
  T_mul : ∀ g h x, T (g*h) x = T g (T h x)
  preserve : ∀ g, MeasurePreserving (T g) μ μ
  tie : X → G → G → Prop
  tie_meas : ∀ a b, MeasurableSet {x | tie x a b}
  tie_equiv : ∀ x, Equivalence (tie x)
  tie_left : ∀ x g a b, tie x (g*a) (g*b) ↔ tie x a b
  tie_shift : ∀ x g a b, tie (T g x) a b ↔ tie x (a*g) (b*g)
  tie_T : ∀ {x a b}, tie x a b → T a x = T b x

attribute [instance] Space.meas Space.sigma

variable {G J : Type} [Group G]

def Space.ValidFin (s : Space G) (x : s.X) (D : Finset G) : Prop :=
  ∀ a ∈ D, ∀ b ∈ D, s.tie x a b → a = b

structure Rows (s : Space G) (K : J → s.X → G → ℝ) : Prop where
  meas : ∀ j a, Measurable (fun x => K j x a)
  tied : ∀ j {x a b}, s.tie x a b → K j x a = K j x b
  bound : ∀ j x, ∃ C : ℝ, ∀ D : Finset G, s.ValidFin x D →
    (∑ a ∈ D, (K j x a)^2) ≤ C
  low : ∀ j (ε : ℝ), 0 < ε → ∃ E : Set s.X, MeasurableSet E ∧
    s.μ E ≤ ENNReal.ofReal ε ∧ ∃ w : s.X → ℝ, Integrable w s.μ ∧
    ∀ x ∉ E, ∀ D : Finset G, s.ValidFin x D → (∑ a ∈ D, (K j x a)^2) ≤ w x

end HTOrbit.V
