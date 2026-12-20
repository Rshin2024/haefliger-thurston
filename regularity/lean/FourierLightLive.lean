import FourierLightNear
import ThinArrayRestricted
/-!
# The subgroup of readings eventually supported in the periodic source ball
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower
open Filter Real Smooth AffinePlot.Sheets Prefix Prefix.Graded Prefix.Torus
open scoped Classical Topology ContDiff
variable {ι I J : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {t : Bootstrap.Parameters} {Q : Round.Plan ι t}
    {i r n k K : ℕ} {g : Lifts ι} {ε d : ℝ}

namespace Light
open AffinePlot AffinePlot.Stairs
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
variable {A W T : ℝ} {p m b N : ℕ}

open Tail.Bar
variable {G H : Type} [Group G] [Group H] {l : ℕ→ℕ}

namespace Samples
variable {P : Finset G} {u : ℕ→G→H}

variable {a : ℕ→G→Pieces ι}


variable {f : ℕ→G→Rapid.Diff (Space ι)}

def active (h : Law f) : Subgroup G where
  carrier := {g | ∀ᶠ j in atTop, f j g ∈ localGroup ι}
  one_mem' := h.one.mono (fun _ e => e.symm ▸ (localGroup ι).one_mem)
  mul_mem' {g k} a b := by
    change ∀ᶠ j in atTop, f j (g*k)∈localGroup ι
    filter_upwards [h g k,a,b] with j e u v
    exact e.symm ▸ (localGroup ι).mul_mem u v
  inv_mem' {g} a := by
    change ∀ᶠ j in atTop, f j (g⁻¹)∈localGroup ι
    filter_upwards [h.inv g,a] with j e u
    exact e.symm ▸ (localGroup ι).inv_mem u

def read (h : Law f) (j : ℕ) (g : active h) : Pieces ι :=
  if e : f j g.val∈localGroup ι then ⟨_,e⟩ else 1

omit [DecidableEq ι] [Nonempty ι] in
lemma read_val (h : Law f) (g : active h) :
    ∀ᶠ j in atTop, (read h j g).val = f j g.val := by
  filter_upwards [show ∀ᶠ j in atTop, f j g.val ∈ localGroup ι from g.property] with j e
  rw [read,dite_eq_left e]

omit [DecidableEq ι] [Nonempty ι] in
lemma read_law (h : Law f) : Law (read h) := by
  intro g k
  filter_upwards [h g.val k.val,read_val h g,read_val h k,read_val h (g*k)] with j u v w e
  apply Subtype.ext
  change (read h j (g*k)).val = (read h j g).val * (read h j k).val
  rw [e,v,w];exact u

omit [DecidableEq ι] [Nonempty ι] in
lemma read_fast (h : Law f) (hl : Tendsto l atTop atTop)
    (w : ∀ g, Rapid.Decays (fun j => (l j:ℝ)) (fun j => f j g)) :
    Fast l (read h) := by
  refine ⟨hl,read_law h,fun g => ?_⟩
  apply Rapid.gauge_sub.mpr
  intro r
  apply Rapid.rate_of_eventual (Rapid.gauge_sub.mp (w g.val) r)
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [read_val h g] with i e
  rw [e]

omit [DecidableEq ι] [Nonempty ι] in
theorem enter (h : Law f) {z : Tail.Bar G} (hz : z∈grade G n) (e : diff G z=0)
    {P : List G} (p : ∀ g∈P, g∈active h)
    (eq : ∀ a b : G→G, (∀ x∈P, a x=b x) → relabel a z=relabel b z) :
    ∃ y : Tail.Bar (active h), y∈grade _ n ∧ diff _ y=0 ∧
      push (active h).subtype y=z := by
  have i : Function.Injective (active h).subtype := Subtype.val_injective
  let r := Function.invFun (active h).subtype
  have s : r 1=1 := (congrArg r (map_one (active h).subtype).symm).trans
    (Function.leftInverse_invFun i _)
  have u : push (active h).subtype (relabel r z)=z := by
    rw [Tail.Bar.push,relabel_comp _ s]
    apply Eq.trans _ (relabel_id z)
    apply eq _ id
    intro x hx
    let y : active h := ⟨x,p _ hx⟩
    exact congrArg (active h).subtype (Function.leftInverse_invFun i y)
  refine ⟨_,relabel_grade r hz,ThinArray.bar_injective (f:=(active h).subtype)
    Subtype.val_injective ?_,u⟩
  rw [push_diff,u,e,map_zero]

end Samples
end Light

end HaefligerThurston.Fourier.Tower
