import Pair.RBridge
import Pair.MxResult

/-! # Enlarge the common support ball and apply the marked profiles -/
namespace HTPair.R
open Metric

theorem trial_of_long {d : Shape} {x : E d} {r β amp L : ℝ}
    (W : WAnalytic x r β amp L) (hβ : 0 < β) (ha : 0 < amp) (hL : 1 ≤ L)
    (hZ : ZLaw d) : Trial W.f := by
  intro G _ _ a hu hK F hf
  obtain ⟨R,hR⟩ := hK
  let L' := max R (r + dist x 0)
  have hs (g : G) (m : ℕ) : Critical.Shift.Supported (closedBall (0 : E d) L') (a g m) := by
    intro y hy
    exact hR g m y (fun h => hy (closedBall_subset_closedBall (le_max_left _ _) h))
  have hx : closedBall x r ⊆ closedBall (0 : E d) L' :=
    closedBall_subset_closedBall' (le_max_right _ _)
  obtain ⟨P⟩ := marked_exists W hβ hL a hu L' hs hx
  exact of_marked W P hZ ha hL hu F hf

end HTPair.R
