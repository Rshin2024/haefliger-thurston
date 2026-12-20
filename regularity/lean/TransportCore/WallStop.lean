import TransportCore.WallRetreat

/-! An unbounded direct sum requires no common stopping time.
The stable correction and the retraction are additive. -/
noncomputable section
namespace FiniteOrderTools.Wall
open FiniteOrderTools.Refinement
variable {V U : Type} [AddCommGroup V] [AddCommGroup U]
    {c : Differential V} {b : Differential U} {n m r : ℕ} {z : V}

namespace Retreat
variable {T : Retreat c} (s : T.Stops)


def halt (s : T.Stops) (x : V) := (s x).choose
lemma at_halt (x : V) : T.step (halt s x) x ∈ T.J := (s x).choose_spec

lemma halt_agree (s : T.Stops) (e : T.step n z ∈ T.J) :
    T.walk (halt s z) z = T.walk n z := by
  exact ((T.stabilize (at_halt s z) (le_max_left _ n)).2).symm.trans
    (T.stabilize e (le_max_right (halt s z) _)).2

def homotopy (s : T.Stops) : V →+ V where
  toFun x := T.walk (halt s x) x
  map_zero' := map_zero _
  map_add' x y := by
    let t := max (halt s x) (halt s y)
    have l : T.step t x ∈ T.J := by
      rw [(T.stabilize (at_halt s x) (le_max_left _ (halt s y))).1];exact at_halt s x
    have r : T.step t y ∈ T.J := by
      rw [(T.stabilize (at_halt s y) (le_max_right (halt s x) _)).1];exact at_halt s y
    have a : T.step t (x+y) ∈ T.J := by rw [map_add];exact T.J.add_mem l r
    rw [halt_agree s l,halt_agree s r,halt_agree s a,map_add]

def retract (s : T.Stops) :=
  AddMonoidHom.id _ - (c.d.comp (homotopy s) + (homotopy s).comp c.d)

lemma homotopy_eq (s : T.Stops) (e : T.step n z ∈ T.J) :
    homotopy s z = T.walk n z := halt_agree s e

lemma retract_value (s : T.Stops) (x : V) :
    retract s x = x - (c.d (homotopy s x) + homotopy s (c.d x)) := rfl

lemma retract_eq (s : T.Stops) (e : T.step n z ∈ T.J) :
    retract s z = T.step n z := by
  have u : T.step n (c.d z) ∈ T.J := by rw [←step_chain];exact T.stable _ e
  rw [retract_value,homotopy_eq s e,homotopy_eq s u,T.telescope,sub_sub_cancel]

lemma onto (s : T.Stops) (x : V) : retract s x ∈ T.J := by
  rw [retract_eq s (at_halt s x)]
  exact at_halt s x

lemma fixes (s : T.Stops) (e : z ∈ T.J) : retract s z = z :=
  retract_eq s (n:=0) e

lemma zero_on (s : T.Stops) (e : z ∈ T.J) : homotopy s z = 0 :=
  homotopy_eq s (n:=0) e

lemma chain (s : T.Stops) (x : V) : c.d (retract s x) = retract s (c.d x) := by
  rw [retract_value,map_sub,map_add,c.sq,zero_add,retract_value,c.sq,map_zero,add_zero]

theorem identity (s : T.Stops) (x : V) :
    c.d (homotopy s x) + homotopy s (c.d x) = x - retract s x := by
  rw [retract_value,sub_sub_cancel]

end Retreat
end FiniteOrderTools.Wall
