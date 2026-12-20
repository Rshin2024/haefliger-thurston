import Range.BSplit
import Range.BBall

/-! Lower homology of an open carrier diffeomorphic to a round ball. -/
noncomputable section
namespace HTRange
open FiniteTransport

variable {n r : ℕ} {U : Set (E n)}

/-- Package the two changes of coordinates in the ball-like hypothesis. -/
theorem BallLike.openEquiv (hU : BallLike r U) :
    ∃ (c : E n) (R : ℝ), 0 < R ∧ Nonempty (OpenEquiv r (Metric.ball c R) U) := by
  obtain ⟨hU,c,R,F,G,hR,hF,hG,hL,hB,hf,hg⟩ := hU
  exact ⟨c,R,hR,⟨⟨F,G,Metric.isOpen_ball,hU,hL,hB,hF,hG,hf,hg⟩⟩⟩

/-- Transport each lower-degree Euclidean filling through a round ball
and then through the prescribed change of coordinates. -/
theorem ballLike_fill {n r p : ℕ} (hr : 1 ≤ r)
    (h : ∀ M : Marks, ∀ j : ℕ, j < p → Fill (Z n r M Set.univ) j)
    (M : Marks) {U : Set (E n)} (hU : BallLike r U) (j : ℕ) (hj : j < p) :
    Fill (Z n r M U) j := by
  obtain ⟨c,R,hR,⟨F⟩⟩ := hU.openEquiv
  exact fill_openEquiv F (ball_fill hr h M c R hR j hj)

end HTRange
