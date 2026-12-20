import Gap.PBridge
import Gap.SBounds

/-! The finite-word trace estimate for the restricted gap. -/
namespace Gap
open Filter

theorem powerTrace_bound : ∀ᶠ X : ℝ in atTop, TraceBound X :=
  P.trace_of_pointwise trc_bounds

#print axioms powerTrace_bound

end Gap
