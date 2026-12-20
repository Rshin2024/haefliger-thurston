import Peak.MMain
import Peak.ADetect
import Peak.WGenerator

/-! # Independent integral bar cycles in every detected degree -/
noncomputable section
namespace Peak.M

theorem independent_family {d : Shape} : IndependentFamily d :=
  obstruction_family generator (gdetect d)

#print axioms independent_family
end Peak.M
