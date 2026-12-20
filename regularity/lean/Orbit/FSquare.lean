import Orbit.FTotal
import Orbit.FMass

/-! # The thresholded mass also controls the unweighted squared cutoff -/
noncomputable section
namespace HTOrbit.F
open MeasureTheory Metric

variable {d : Shape} {n : ℕ} {G : Grid d n} {x : E d} {r δ β ε a L : ℝ}

theorem square_integrable (h : GridData x r β a L G) :
    Integrable (fun y => (G.total y)^2) volume := by
  apply (h.total_cont.pow 2).integrable_of_hasCompactSupport
  apply HasCompactSupport.intro (isCompact_closedBall x r)
  intro y hy
  simp [h.total_out y hy]

theorem threshold_le_square (h : GridData x r β a L G) :
    (∫ y, max 0 (2 * G.total y - 1) * (G.total y)^2) ≤ ∫ y, (G.total y)^2 := by
  have hc : Continuous (fun y => max 0 (2 * G.total y - 1) * (G.total y)^2) :=
    (continuous_const.max ((continuous_const.mul h.total_cont).sub continuous_const)).mul
      (h.total_cont.pow 2)
  have hi : Integrable (fun y => max 0 (2 * G.total y - 1) * (G.total y)^2) volume := by
    apply hc.integrable_of_hasCompactSupport
    apply HasCompactSupport.intro (isCompact_closedBall x r)
    intro y hy
    simp [h.total_out y hy]
  refine integral_mono hi (square_integrable h) fun y => ?_
  exact mul_le_of_le_one_left (sq_nonneg _) (max_le zero_le_one (by linarith [h.total_le y]))

theorem square_lower (h : GridOK x r δ β ε a L G) :
    β ≤ ∫ y, (G.total y)^2 :=
  h.mass.trans (threshold_le_square h.toGridData)

end HTOrbit.F

