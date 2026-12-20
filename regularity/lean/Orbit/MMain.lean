import Orbit.MDense
import Orbit.MEval
import Orbit.ASubseq

/-!
# From the finite analytic tests to ordinary integral bar classes

A filling supplies the finite set of letters on which the selected
cochain is required to satisfy the cocycle identity.
-/

noncomputable section
namespace HTOrbit.M

theorem obstruction_family {d : Shape} (gen : Produces d Experiment) (det : GDetect d) :
    IndependentFamily d := by
  refine dense_family gen ?_ ?_
  · intro f h φ hφ
    exact experiment_subseq h hφ
  intro l k z w F i hi f hu hf hsep hm hex hq h
  exact obstruction det i hi hu hf hsep hm hex hq h

#print axioms obstruction_family
end HTOrbit.M
