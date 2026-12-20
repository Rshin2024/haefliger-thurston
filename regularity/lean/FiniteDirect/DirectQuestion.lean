import FiniteDirect.Order
import FiniteDirect.SmoothConjecture

/-!
# Direct finite-order Haefliger–Thurston questions

The definitions depend only on the topology of the finite-order germ
groupoid and its derivative. The extension assertion uses ordinary
round spheres and closed Euclidean balls. In particular a map on
a zero-sphere prescribes both endpoints of a path.
-/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteQuestion
open FiniteOrderTools.FiniteGerms
open scoped Topology

/-- The question at every point of the path-space fiber. -/
def Connectivity : Prop :=
  ∀ n : ℕ, 0 < n → ∀ y : Framed n, ∀ i : ℕ, i ≤ n+1 →
    Subsingleton (HomotopyGroup.Pi i (Framed n) y)

/-- Exact extension from degree zero through n+1. -/
def Extension : Prop :=
  ∀ n : ℕ, 0 < n → ∀ i : ℕ, i ≤ n+1 →
    ∀ f : C(↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (i+1))) 1),Framed n),
      ∃ g : C(↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin (i+1))) 1),Framed n),
        ∀ z : ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (i+1))) 1),
          g ⟨z.val,Metric.sphere_subset_closedBall z.property⟩ = f z

end FiniteQuestion
