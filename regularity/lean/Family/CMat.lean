import Family.Base

/-! Common matrix bounds for the action on oscillatory tensors. -/
namespace HTFamily
structure MatOK {d : ℕ} (C : ℝ) (A : Matrix d) : Prop where
  upper : ‖A‖ ≤ C + 1
  lower : ∀ θ : E d, ‖θ‖ ≤ (C + 1) * ‖trans A θ‖
  pos : 0 < A.det

end HTFamily
