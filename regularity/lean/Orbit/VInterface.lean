import Orbit.VIndex

/-! # Output of the column selection on a measured orbit -/

namespace HTOrbit.V
open MeasureTheory
open scoped ENNReal

variable {G J : Type} [Group G] [Countable G]

structure Selected (s : Space G) (K : J → s.X → G → ℝ) (S : Set s.X)
    (ε : ℝ) (x : s.X) (v : s.O x → ℝ) : Prop where
  mem : x ∈ S
  diag : 1 - ε ≤ v (s.o x)
  bound : ∀ D : Finset (s.O x), (∑ a ∈ D, (v a)^2) ≤ 1
  support : ∀ a : s.O x, v a ≠ 0 → s.T a.val x ∈ S
  row : ∀ j (u : s.O x),
    Summable (fun a : s.O x => K j (s.T u.val x) (a.val * u.val⁻¹) * v a)
  square : ∀ j, Summable (fun u : s.O x =>
    (∑' a : s.O x, K j (s.T u.val x) (a.val * u.val⁻¹) * v a)^2)

def Selection (G J : Type) [Group G] [Countable G] : Prop :=
  ∀ (s : Space G) (K : J → s.X → G → ℝ), Rows s K →
  ∀ (S : Set s.X), MeasurableSet S → 0 < s.μ S → s.μ S < ∞ →
  ∀ ε : ℝ, 0 < ε → ∃ (x : s.X) (v : s.O x → ℝ), Selected s K S ε x v

end HTOrbit.V
