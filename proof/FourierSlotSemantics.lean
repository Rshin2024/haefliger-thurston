import FourierSlotLines
/-!
# Representatives of based observations in the original Euclidean coordinates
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

variable {σ : Localize.Label ι N}
    {F G : I→FiniteSlot.Plot (Space ι) n}
    {X Y : (Model σ β).Plot n}



def represent (X : (Model σ β).Plot n) (F : I→FiniteSlot.Plot (Space ι) n) :=
  Represents (fun t => (X.val t).val) (fun i t z => observation σ ((F i).val t) z)

lemma base (β : ThinArray.Weight I) (σ : Localize.Label ι N) (n : ℕ) :
    represent ((Model σ β).model.base n) (fun _ => FiniteSlot.Plot.base) := by
  intro t
  exact (Describes.one β _).congr (Eventually.of_forall fun _ z =>
    ((frame σ).apply_symm_apply z).symm)

lemma eventual (p : represent X F) (e : F =ᶠ[cofinite] G) : represent X G := by
  intro t
  exact (p t).congr (e.mono (fun _ h _ => by dsimp only;rw [h]))

lemma equal_iff (p : represent X F) (q : represent Y G) :
    X=Y ↔ F =ᶠ[cofinite] G := by
  constructor
  · rintro rfl
    filter_upwards [Represents.uniform p q] with i h
    apply FiniteSlot.Plot.ext
    intro t
    apply Equiv.ext
    intro z
    have e := congrFun (h t) (frame σ z)
    change frame σ ((F i).val t ((frame σ).symm (frame σ z))) =
      frame σ ((G i).val t ((frame σ).symm (frame σ z))) at e
    rw [Equiv.symm_apply_apply] at e
    exact (frame σ).injective e
  · intro h
    apply Observations.Label.ext
    exact fun t => Subtype.ext ((eventual p h t).unique (q t))

lemma inverse_description (p : represent X F) (t : Choice I n) :
    Describes (X.val t).val⁻¹ (fun i z => (observation σ ((F i).val (t i)))⁻¹ z) := by
  filter_upwards [p t,raw_inv (X.val t).val] with i h q
  intro z
  have f : ThinArray.Slit.raw (X.val t).val i=observation σ ((F i).val (t i)) := Equiv.ext h
  rw [q,Pi.inv_apply,f]

lemma sample (p : represent X F) (v : Fin (m+1)→Point n) :
    represent ((Rect.action (Model σ β)).sample X v) (fun i => (F i).pull v) := by
  intro t
  let u := fun _ : I => v (Fin.last m)
  have e := (p (pullChoice v t)).mul (inverse_description p u)
  change Describes ((X.restrict v).val t).val _
  rw [Observations.Label.restricted]
  apply e.congr
  filter_upwards with i
  intro z
  rw [FiniteSlot.Plot.pull_apply,observation,act_mul,act_inv]
  rfl

end Boxes

end HaefligerThurston.Fourier.Slot
