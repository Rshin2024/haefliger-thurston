import PlainQuestion
import Mathlib.Topology.CWComplex.Classical.Finite

/-!
# The derivative lifting question

The upper bound applies to the cells attached to A. The classifier on
A and the entire comparison homotopy there are prescribed, with equality
at every point after extension. Only the statement of the main question
and mathlib are imported.
-/
noncomputable section
namespace PlainHaefliger
open scoped Topology unitInterval
open Set Topology

def DerivativeQuestion : Prop :=
  ∀ (n : ℕ) (X : Type) [TopologicalSpace X] [T2Space X] (A : Set X)
    [RelCWComplex (univ : Set X) A],
    (∀ j : ℕ, 2*n+1 < j → IsEmpty (RelCWComplex.cell (univ : Set X) j)) →
    ∀ (b : C(X,BGL n)) (a : C(↥A,BGamma n)) (H : C(↥A,C(I,BGL n))),
      (∀ z : A, H z 0 = normal n (a z) ∧ H z 1 = b z) →
      ∃ (u : C(X,BGamma n)) (K : C(X,C(I,BGL n))),
        (∀ x, K x 0 = normal n (u x) ∧ K x 1 = b x) ∧
        (∀ z : A, u z = a z ∧ K z = H z)

end PlainHaefliger
