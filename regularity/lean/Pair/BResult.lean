import Pair.BTransfer
import Pair.VRows

/-! # A degree-two detector for every finite list of bar relations -/
namespace HTPair

/-- Averaging one and the same column for the two scalar channels
makes the prescribed commuting pair evaluate to one. -/
theorem gdetect (d : Shape) : GDetect d := by
  apply B.gdetect_of_profile
  intro G _ _ F flatG hc P data
  exact B.detect_of_data hc data data.coeffs.rows data.coeffs.K_eq

#print axioms gdetect
end HTPair

