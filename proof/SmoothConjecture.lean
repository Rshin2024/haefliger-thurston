import GermFiber

/-!
# The smooth Haefliger--Thurston statement

No transport or homology construction is imported by this statement.
The degree-zero homotopy set in mathlib is the set of path components.
The classifying spaces and their pointed fiber are in GermFiber.
-/
noncomputable section
namespace HaefligerThurston
open Geometric
open scoped Topology

/-- The smooth framed Haefliger classifying space has no homotopy
through twice the codimension. -/
def SmoothConjecture : Prop :=
  ∀ n : ℕ, 0 < n → ∀ i : ℕ, i ≤ 2*n →
    Subsingleton (π_ i (Framed n) (basepoint n))

/-- The range strictly below n of the classical initial connectivity theorem. -/
def InitialConnectivity : Prop :=
  ∀ n : ℕ, 0 < n → ∀ i : ℕ, i < n →
    Subsingleton (π_ i (Framed n) (basepoint n))

end HaefligerThurston
