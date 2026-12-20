import Gap.Targets

/-! # Uniform scalar estimates used in the arithmetic sum -/
namespace Gap

def TrcBounds (X : ℝ) : Prop :=
  ∀ N : ℝ, X^400 ≤ N → N ≤ X^401 → ∀ A : Mat ℝ, A.det = 1 → A.Bound X →
    |trc N A| ≤ X^403 ∧
    (A.a ≠ A.d → |trc N A| ≤ X^205 / Real.sqrt |A.a - A.d|) ∧
    (1 / X^240 ≤ |A.delta| → |trc N A| ≤ 1 / X^24)

end Gap
