import Orbit.GSphereFailure
import Orbit.GTransport
import Orbit.MMain

/-! # Geometric consequences of the family of alternating n-color tori -/
noncomputable section
namespace HTOrbit.G
open scoped Topology

/-- Each basepoint has a homotopy obstruction after the universal
connectivity range and at or before twice the codimension. -/
theorem failure_at_of (h : Obstruction) (n r : ℕ) (hr : 2 ≤ r)
    (hn : 2 ≤ n) (lo : n < 2*(r-1)) (x : Fiber n r) :
    ∃ i : ℕ, n+1 < i ∧ i ≤ 2*n ∧ Nontrivial (π_ i (Fiber n r) x) :=
  failure (joint_many (h (setting n r hr hn lo))) x

theorem sphere_at_of (h : Obstruction) (n r : ℕ) (hr : 2 ≤ r)
    (hn : 2 ≤ n) (lo : n < 2*(r-1)) :
    ∃ i : ℕ, n+1 < i ∧ i ≤ 2*n ∧
      ∃ f : C(Sph.Round i, Fiber n r), ¬ ∃ g : C(Sph.ClosedBall i, Fiber n r),
        ∀ z : Sph.Round i, g ⟨z.val, Metric.sphere_subset_closedBall z.property⟩ = f z :=
  obstruction_sphere (joint_many (h (setting n r hr hn lo)))

/-- The analytic ingredients can be supplied independently. -/
theorem obstruction_of (make : ∀ d : Shape, M.Produces d Experiment)
    (detect : ∀ d : Shape, GDetect d) : Obstruction :=
  fun d => M.obstruction_family (make d) (detect d)

#print axioms failure_at_of
#print axioms sphere_at_of
#print axioms obstruction_of
end HTOrbit.G
