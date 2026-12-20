import Family.WAssemble
import Family.WLimit
import Family.RRule

/-! # Oscillating witnesses for every positive d

Two disjoint colors in dimension 2d realize the common finite test
assignments. The integrated transformation law uses weak convergence
and the transport calculation for exact derivatives. -/
namespace HTFamily

/-- In every prescribed ball and C^(d+1) neighborhood, the two
diffeomorphism sequences and their scalar and tensor signals satisfy
all the requirements of the detecting experiment. -/
theorem generator {d : ℕ} [NeZero d] : Generator d :=
  match_generator select_matches (envelope mat_costs) waveRule

#print axioms generator
end HTFamily

