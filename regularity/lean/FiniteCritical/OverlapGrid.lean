import FiniteCritical.OverlapBase
import FiniteCritical.RapidNorm

/-!
# Interfaces for Whitney data and the flat exceptional displacement

The constant K in Grid bounds side lengths, the depth/side comparison
and the finitely many scaled derivative bounds through order r.  Neither
K nor M depends on the number of actors in an assignment.
-/

noncomputable section
namespace Critical.Overlap

open Set Metric

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The data used from (10). The regions small and big are the closed
5/4 and 2 dilates of the same cube. -/
structure Grid (I : Type*) (O : Set X) (r M : ℕ) (K : ℝ) where
  small : I → Set X
  big : I → Set X
  side : I → ℝ
  ρ : I → X → ℝ
  active : X → Finset I
  constant : 1 ≤ K
  positive : ∀ q, 0 < side q
  bounded : ∀ q, side q ≤ K
  largeFinite : ∀ a : ℝ, 0 < a → {q | a ≤ side q}.Finite
  membership : ∀ x q, q ∈ active x ↔ x ∈ small q
  count : ∀ x, (active x).card ≤ M
  inside : ∀ q, small q ⊆ O
  depth_le : ∀ q x, x ∈ small q → depth O x ≤ K * side q
  room : ∀ q x y, x ∈ small q → dist x y < side q / 4 → y ∈ big q
  nonneg : ∀ q x, 0 ≤ ρ q x
  support : ∀ q, tsupport (ρ q) ⊆ small q
  unity : ∀ x ∈ O, ∑ q ∈ active x, ρ q x = 1
  regular : ∀ q, ContDiff ℝ r (ρ q)
  scaled : ∀ q x j, j ≤ r → ‖iteratedFDeriv ℝ j (ρ q) x‖ ≤ K / side q ^ j

/-- The field h₁ from (11)–(12). The little-o modulus is not used by
the uniform estimates and need not be shared across inputs. -/
structure Flat (E : Set X) (h : X → X) (r : ℕ) (A : ℝ) : Prop where
  regular : ContDiff ℝ r h
  nonneg : 0 ≤ A
  outside : ∀ x, x ∉ E → ∀ j ≤ r, iteratedFDeriv ℝ j h x = 0
  jet : ∀ x j, j ≤ r → ‖iteratedFDeriv ℝ j h x‖ ≤ A * depth E x ^ (r-j)
  little : ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
    ∀ x, depth E x < δ → ∀ j ≤ r, ‖iteratedFDeriv ℝ j h x‖ ≤ η * depth E x ^ (r-j)

end Critical.Overlap

