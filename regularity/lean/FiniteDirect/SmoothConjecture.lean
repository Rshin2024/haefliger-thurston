import FiniteDirect.Order
import FiniteDirect.GermFiber

/-!
# The Haefliger--Thurston statement for a fixed finite positive order

No transport or homology construction is imported by this statement.
The degree-zero homotopy set in mathlib is the set of path components.
The classifying spaces and their pointed fiber are in GermFiber.
-/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteOrderTools
open FiniteGerms
open scoped Topology

/-- For the fixed order r ≥ 1, the framed Haefliger classifying space is
connected through twice the codimension. -/
def FiniteConjecture : Prop :=
  ∀ n : ℕ, 0 < n → ∀ i : ℕ, i ≤ 2*n →
    Subsingleton (π_ i (Framed n) (basepoint n))

/-- The range strictly below n of the classical initial connectivity theorem. -/
def InitialConnectivity : Prop :=
  ∀ n : ℕ, 0 < n → ∀ i : ℕ, i < n →
    Subsingleton (π_ i (Framed n) (basepoint n))

end FiniteOrderTools
