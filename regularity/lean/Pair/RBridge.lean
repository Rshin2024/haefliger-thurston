import Pair.RBuild
import Pair.RCovar
import Pair.RWitness
import Pair.RRestrict
import Pair.RValues

/-! # Tensor profiles for a countable group of marked actors
All spatial identities hold on one invariant set. Tensor coefficients
retain their dependence on the terminal frequency. -/
noncomputable section
namespace HTPair.R

variable {d : Shape} {G : Type} [Group G] {a : G →* Maps d} {x : E d} {r β amp L R : ℝ}
    (W : WAnalytic x r β amp L) (P : Marked d G a W.N W.G R)

include P in
theorem of_marked [Countable G] (hZ : ZLaw d) (ha : 0 < amp) (hL : 1 ≤ L)
    (hu : ∀ g, uniformD (a g))
    (F : Fin d.p → G) (hf : ∀ i, flat (forms (a (F i)) - forms (W.f i))) :
    ∃ D : Dynamics d G, Nonempty (TensorData D F (fun g => flat (forms (a g)))) := by
  let T := theory W P ha hu
  obtain ⟨v⟩ := T.values
  have hv := model_flat W P ha hu F hf
  let C : RData (world P ha) F (fun g => flat (forms (a g))) := {
    V := v.V
    V_meas := v.V_meas
    V_tie := v.V_tie
    V_mul := v.V_mul
    V_flat := v.V_flat
    energy := v.energy
    hit := v.hit F hv
    miss := v.miss F hv
    long := model_long W P hZ ha hL hu v }
  exact C.profile

end HTPair.R
