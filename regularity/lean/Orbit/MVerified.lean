import Orbit.MMain
import Orbit.BResult
import Orbit.WGenerator

/-! # Independent integral bar cycles from the determinant detector -/
noncomputable section
namespace HTOrbit.M

theorem independent_family {d : Shape} : IndependentFamily d :=
  obstruction_family generator (gdetect d)

#print axioms independent_family
end HTOrbit.M
