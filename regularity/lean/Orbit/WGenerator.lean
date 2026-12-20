import Orbit.WAssemble
import Orbit.RResult

/-! # Disjoint witnesses for the top-dimensional determinant pairing -/
namespace HTOrbit

theorem generator {d : Shape} : M.Produces d Experiment :=
  generator_of_trial trial

#print axioms generator

end HTOrbit
