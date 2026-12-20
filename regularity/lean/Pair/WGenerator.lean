import Pair.WAssemble
import Pair.FGrid
import Pair.PSelect
import Pair.STone
import Pair.RResult

/-! # Disjoint witnesses for the two-color pairing -/
namespace HTPair

theorem generator {d : Shape} : M.Produces d Experiment :=
  generator_of_trial F.grid_exists (tone_exists d) (P.selection d) trial

#print axioms generator

end HTPair
