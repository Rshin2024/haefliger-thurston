import Orbit.RWorld
import Orbit.RGram
import Orbit.RCovar
import Orbit.RWitness
import Orbit.RRestrict
import Orbit.RValues

/-! # From scalar Gram limits to the full marked tensor profile -/
noncomputable section
namespace HTOrbit.R
open MeasureTheory Filter

variable {d : Shape}

private theorem flat_transfer {U V Z : Probe d} (hf : flat (U - V)) (hz : err (V - Z)) :
    flat (U - Z) := by
  obtain ⟨B,hB,h⟩ := hf
  refine ⟨B,hB,?_⟩
  intro ε hε
  filter_upwards [h (ε/2) (half_pos hε), hz (ε/2) (half_pos hε)] with m hm hn
  intro y
  have e : (U - Z - (fun _ => B) : Probe d) = (U - V - (fun _ => B)) + (V - Z) := by
    abel
  rw [e, Pi.add_apply, Pi.add_apply]
  exact (norm_add_le ..).trans ((add_le_add (hm y) (hn y)).trans_eq (add_halves _))

variable {G : Type} [Group G] {a : G →* Maps d} {x : E d} {r β amp L R : ℝ}
    (W : WAnalytic x r β amp L) (P : Marked d G a W.N W.G R)

def theory (ha : 0 < amp) (hu : ∀ g, uniformD (a g)) : Theory (world P ha) a where
  U := probes W P
  uniform := hu
  stable := probes_regular W P hu
  add := probes_add W P
  smul := probes_smul W P
  weak := probes_weak W P hu
  gram := probes_gram W P hu
  move := probes_emp W P _ rfl rfl

include P in
/-- The empirical choices have been made before the countable group of
labels is supplied. Only the resulting mark law is used at this stage. -/
theorem of_marked [Countable G] (ha : 0 < amp) (hu : ∀ g, uniformD (a g))
    (F : Fin d.p → G) (hf : ∀ i, flat (forms (a (F i)) - forms (W.f i))) :
    Nonempty (Profile d G F (fun g => flat (forms (a g)))) := by
  let T := theory W P ha hu
  obtain ⟨v⟩ := T.values
  have hv (i : Fin d.p) : flat (forms (a (F i)) -
      fun m y => T.U i 1 1 m y • axis i) :=
    flat_transfer (hf i) (probes_approx W P i)
  let C : RData (world P ha) F (fun g => flat (forms (a g))) := {
    V := v.V
    V_meas := v.V_meas
    V_tie := v.V_tie
    V_mul := v.V_mul
    V_flat := v.V_flat
    energy := v.energy
    hit := v.hit F hv
    miss := v.miss F hv }
  exact C.profile

end HTOrbit.R
