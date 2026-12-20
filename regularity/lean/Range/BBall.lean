import Range.BOpen
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Transfer from Euclidean space to an open round ball -/
noncomputable section
namespace HTRange
open FiniteTransport OpenPartialHomeomorph

variable {n : ℕ}

/-- The smooth radial identification of Euclidean space with a positive-radius
open ball, including its inverse on the whole target. -/
def openEquiv_ball (r : ℕ) (c : E n) (R : ℝ) (hR : 0 < R) :
    OpenEquiv r Set.univ (Metric.ball c R) := by
  let e : OpenPartialHomeomorph (E n) (E n) := univBall c R
  have hs : e.source = Set.univ := univBall_source c R
  have ht : e.target = Metric.ball c R := univBall_target c hR
  exact ⟨e, e.symm, isOpen_univ, Metric.isOpen_ball,
    hs ▸ e.leftInvOn, ht ▸ e.rightInvOn, hs ▸ ht ▸ e.mapsTo, ht ▸ hs ▸ e.mapsTo_symm,
    (contDiff_univBall (n := r)).contDiffOn, contDiffOn_univBall_symm (n := r)⟩

/-- Lower-degree fillings for all marked models on Euclidean space restrict
to the same range on every open round ball via a fixed smooth chart. -/
theorem ball_fill {r p : ℕ} (_hr : 1 ≤ r)
    (h : ∀ M : Marks, ∀ j : ℕ, j < p → Fill (Z n r M Set.univ) j)
    (M : Marks) (c : E n) (R : ℝ) (hR : 0 < R) (j : ℕ) (hj : j < p) :
    Fill (Z n r M (Metric.ball c R)) j :=
  fill_openEquiv (openEquiv_ball r c R hR) (h M j hj)

end HTRange
