import Peak.Base

/-! Common matrix bounds for the action on oscillatory tensors. -/
namespace Peak
structure MatOK {d : Shape} (C : ℝ) (A : Matrix d) : Prop where
  upper : ‖A‖ ≤ C + 1
  lower : ∀ θ : E d, ‖θ‖ ≤ (C + 1) * ‖trans A θ‖
  pos : 0 < A.det

end Peak
