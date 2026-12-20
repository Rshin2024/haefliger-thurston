import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Group.Indicator
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Dual condition for the assignment of arbitrary sets

The weights live on a finite set of test points. A common lower bound on
the masses of the choices in each row is enough, without specifying any
tie-breaking rule for the row minima.
-/

namespace Critical.Allocation

variable {Q G X : Type*}

/-- Finite-test probability bound used in the spatial assignment lemma. -/
def DualBound (S : Q → G → Set X) (θ : ℝ) : Prop :=
  ∀ (s : Finset Q) (t : Finset X) (w : X → ℝ),
    (∀ x ∈ t, 0 ≤ w x) → (∑ x ∈ t, w x) = 1 →
    ∀ (u : Q → ℝ), (∀ q ∈ s, 0 ≤ u q) →
      (∀ q ∈ s, ∀ g, u q ≤ ∑ x ∈ t, (S q g).indicator w x) →
        ∑ q ∈ s, u q ≤ θ

end Critical.Allocation
