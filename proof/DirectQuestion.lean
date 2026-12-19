import SmoothConjecture

/-!
# Direct smooth Haefliger–Thurston questions

The definitions depend only on the topology of the smooth germ
groupoid and its derivative. The extension assertion uses ordinary
round spheres and closed Euclidean balls. In particular a map on
a zero-sphere prescribes both endpoints of a path.
-/
noncomputable section
namespace DirectQuestion
open HaefligerThurston.Geometric
open scoped Topology

/-- The question at every point of the path-space fiber. -/
def Connectivity : Prop :=
  ∀ n : ℕ, 0 < n → ∀ y : Framed n, ∀ i : ℕ, i ≤ 2*n →
    Subsingleton (HomotopyGroup.Pi i (Framed n) y)

/-- Exact extension from degree zero to twice the codimension. -/
def Extension : Prop :=
  ∀ n : ℕ, 0 < n → ∀ i : ℕ, i ≤ 2*n →
    ∀ f : C(↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (i+1))) 1),Framed n),
      ∃ g : C(↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin (i+1))) 1),Framed n),
        ∀ z : ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (i+1))) 1),
          g ⟨z.val,Metric.sphere_subset_closedBall z.property⟩ = f z

/-- The specific extension problem in codimension two. -/
def Four : Prop :=
  ∀ f : C(↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1),Framed 2),
    ∃ g : C(↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin 5)) 1),Framed 2),
      ∀ z : ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1),
        g ⟨z.val,Metric.sphere_subset_closedBall z.property⟩ = f z

end DirectQuestion
