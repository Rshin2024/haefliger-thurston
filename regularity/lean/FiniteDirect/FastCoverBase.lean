import FiniteDirect.Order
import FiniteDirect.Fast
import FiniteDirect.GermBall

/-! A partition subordinate to a cover of the simplex boundary.
Each weight is represented near a common coordinate by a smooth germ. -/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteOrderTools.FiniteGerms.Fast
open scoped ContDiff Topology
open Filter Hur.SphereGlue

structure Cover {i : ℕ} {J : Type} (V : J → Set (Edge i)) (n : ℕ) where
  κ : Type
  [finite : Fintype κ]
  lab : κ → J
  r : C(Edge i, Model n)
  inside : ∀ x, r x ∈ plane n i
  weight : κ → Edge i → Model n → ℝ
  smooth : ∀ b x, ContDiff ℝ FiniteDirect.order (weight b x)
  agree : ∀ b x, ∀ᶠ y in 𝓝 x, weight b x =ᶠ[𝓝 (r y)] weight b y
  off : ∀ b x, x ∉ V (lab b) → weight b x =ᶠ[𝓝 (r x)] 0
  nonneg : ∀ b x, 0 ≤ weight b x (r x)
  total : ∀ x, ∑ b, weight b x (r x) = 1

attribute [instance] Cover.finite

end FiniteOrderTools.FiniteGerms.Fast
