import Pair.MMain
import Pair.BResult
import Pair.WGenerator

/-! # Independent integral bar cycles for the two-color detector -/
noncomputable section
namespace HTPair.M

theorem independent_family {d : Shape} : IndependentFamily d :=
  obstruction_family generator (gdetect d)

#print axioms independent_family
end HTPair.M
