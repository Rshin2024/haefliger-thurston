import FourierSlotTests
/-!
# The actual based tail label after changing all rectangular coordinates
-/
noncomputable section
namespace HaefligerThurston.Fourier.Slot
open Filter Real Smooth AffinePlot AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff RealInnerProductSpace
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open ThinArray.Slit.Analysis
variable {ι : Type} [Fintype ι] {n r m k b : ℕ}
    {A B C : ℕ→ℝ} {d δ ε ρ : ℝ}
    {x y : Point n→Equiv.Perm (Space ι)}

open Graph Graph.Color
variable {N : ℕ} {M : Localize.Markers ι N} {R : Set ι} {a : ι→ℝ} {z : Space ι}

namespace Boxes

variable {i : ι} {c : Code M R}
open ThinArray.Slit

open ThinArray.Internal.Comparison (Trivial)
variable [DecidableEq ι] {I : Type} {u : Direction I R} {β : ThinArray.Weight I}
   {W : ThinArray.Witness β}

variable {σ : Localize.Label ι N} {F G : I→Point n→Equiv.Perm (Space ι)}
    {W' : ThinArray.Witness β}

abbrev Raw (σ : Localize.Label ι N) (W : ThinArray.Witness β)
    (F : I→Point n→Equiv.Perm (Space ι)) :=
  Array W (fun _ => reserved σ.walls (Base σ)) F

variable (h : σ.Protected Set.univ) (X : Raw σ W F) (Y : Raw σ W' G)


def shown (t : Choice I n) := (shows h X t).choose

lemma spec (t : Choice I n) :
    Describes (shown h X t).val (fun i z => observation σ (F i (t i)) z) :=
  (shows h X t).choose_spec

lemma valid : (Model σ β).observations.accepts n (shown h X) := by
  refine ⟨W,_,joint (first σ) (Base σ) X.rapid,fun t => (spec h X t).congr ?_⟩
  exact Eventually.of_forall (fun i z => (add_sub_cancel _ _).symm)

def label : (Model σ β).Plot n := Observations.Label.basedAt _ _ (valid h X)

lemma based :
    Represents (fun t => ((label h X).val t).val)
      (fun i t z => observation σ ((X.plot i).val t) z) := by
  intro t
  let t₀ : Choice I n := fun _ => AffinePlot.last n
  let p := (shown h X t₀).val
  have u : Describes p⁻¹ (fun i z => (observation σ (F i (AffinePlot.last n)))⁻¹ z) := by
    filter_upwards [raw_inv p,spec h X t₀] with i hi e
    intro z
    have w : ThinArray.Slit.raw p i=observation σ (F i (AffinePlot.last n)) := Equiv.ext e
    rw [hi,Pi.inv_apply,w]
  apply ((spec h X t).mul u).congr
  filter_upwards with i
  intro z
  change act (first σ) (Base σ) (F i (t i))
      ((act (first σ) (Base σ) (F i (AffinePlot.last n)))⁻¹ z) =
    act (first σ) (Base σ) (F i (t i)*(F i (AffinePlot.last n))⁻¹) z
  rw [act_mul,act_inv];rfl

lemma equal (e : ∀ᶠ i in cofinite, X.plot i=Y.plot i) : label h X=label h Y := by
  apply Observations.Label.ext
  intro t
  apply Subtype.ext
  apply (based h X t).unique
  apply (based h Y t).congr
  filter_upwards [e] with i hi
  intro z;rw [hi]

end Boxes

end HaefligerThurston.Fourier.Slot
