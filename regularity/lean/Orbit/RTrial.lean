import Orbit.RBridge

/-! # One support ball for the chosen group and the original waves -/
namespace HTOrbit.R
open Metric

variable {d : Shape} {x : E d} {r β amp L : ℝ}

/-- Enlarge the group's compact support ball to contain the sampling region.
No constants in the analytic estimates have to be chosen again. -/
theorem trial_of_marked (W : WAnalytic x r β amp L) (ha : 0 < amp)
    (make : ∀ (G : Type) [Group G] [Countable G] (a : G →* Maps d),
      (∀ g, uniformD (a g)) → ∀ R : ℝ,
      (∀ g m, Critical.Shift.Supported (closedBall (0 : E d) R) (a g m)) →
      closedBall x r ⊆ closedBall (0 : E d) R →
      Nonempty (Marked d G a W.N W.G R)) :
    Trial W.f := by
  intro G _ _ a hu hK F hf
  obtain ⟨R,hR⟩ := hK
  let L' := max R (r + dist x 0)
  have hs (g : G) (m : ℕ) : Critical.Shift.Supported (closedBall (0 : E d) L') (a g m) := by
    intro y hy
    exact hR g m y (fun h => hy (closedBall_subset_closedBall (le_max_left _ _) h))
  have hx : closedBall x r ⊆ closedBall (0 : E d) L' :=
    closedBall_subset_closedBall' (le_max_right _ _)
  obtain ⟨P⟩ := make G a hu L' hs hx
  exact of_marked W P ha hu F hf

end HTOrbit.R
