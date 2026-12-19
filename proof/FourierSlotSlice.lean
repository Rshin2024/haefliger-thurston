import FourierSlotRelations
import FourierSlotLevels
/-!
# Matching one configuration of reserved coordinates on arbitrary collections of slots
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

variable {σ : Localize.Label ι N} {s : I→ℝ} {K : I→Chart ι N b}
    {P Q : I→Palette ι (Set ι) (Fin (n+1))}


structure Uniform (σ : Localize.Label ι N) (K : I→Chart ι N b) : Prop where
  marked : σ.Protected Set.univ
  walls : ∀ i, (K i).label.walls=σ.walls
  chosen : ∀ i, (K i).label.first=σ.first
  axes : ∀ i, (K i).label.reserved=σ.reserved

namespace Uniform

variable (H : Uniform σ K) (X : Reading W s A K P) (Y : Reading W s A K Q)

omit [DecidableEq ι] in
lemma start (H : Uniform σ K) (i : I) : first (K i).label=first σ :=
  congrArg (Graph.center N ∘ ·) (H.chosen i)

def track (H : Uniform σ K) : assignment I σ where
  axis i := (K i).axis
  fixed i j hj := by
    apply (K i).label.coordinate (K i).line
    rw [H.axes];exact hj

omit [DecidableEq ι] in
lemma slabs (H : Uniform σ K) (i : I) :
    Slot.tests K i=reserved σ.walls (Base σ) := by
  rw [Slot.tests,H.walls,H.axes];rfl

omit [DecidableEq ι] in
lemma tail (H : Uniform σ K) (X : Reading W s A K P) :
    Raw σ W (expanded W X.source) := by
  have e : Slot.tests K=fun _ => reserved σ.walls (Base σ) := funext H.slabs
  exact ⟨X.array.finite,X.array.rapid,by rw [←e];exact X.array.seam⟩

def cell (H : Uniform σ K) (X : Reading W s A K P) : (Model σ β).Plot n :=
  label H.marked (H.tail X)

lemma represents (H : Uniform σ K) (X : Reading W s A K P) :
    Represents (fun t => ((H.cell X).val t).val)
      (fun i t z => observation σ ((X.array.plot i).val t) z) :=
  based H.marked (H.tail X)

omit [DecidableEq ι] in
lemma periodic (H : Uniform σ K) (X : Reading W s A K P) (i : I) :
    (FiniteSlot.periodic (seam σ.walls (Base σ))).fits (X.array.plot i) := by
  intro x y e
  obtain ⟨v,rfl,p⟩ := seen e
  exact X.seams _ x v (by rw [H.slabs];exact p)

omit [DecidableEq ι] in
lemma zone (H : Uniform σ K) (i : I) :
    Reading.zone K W i=source W σ H.track i := by
  rw [Reading.zone,H.walls,H.start,H.axes];rfl

omit [DecidableEq ι] in
lemma finite_compact [Nonempty ι] (H : Uniform σ K)
    (X : Reading W s A K P) (Y : Reading W s A K Q) (i : I)
    (v : ∀ h, h≠∅ → Color.Equivalent (plots (P i) h) (plots (Q i) h)) :
    FiniteSlot.Marked (rooms σ.walls (first σ) (Base σ)).total
      (X.array.plot i) (Y.array.plot i) :=
  X.finite_compact Y i (by rw [H.zone];exact tube_covered (Color.primary σ) _ _) v

omit [DecidableEq ι] in
lemma finite_strip (H : Uniform σ K)
    (X : Reading W s A K P) (Y : Reading W s A K Q) (i : I) (j : Base σ)
    (v : ∀ h, j.val∉h → Color.Equivalent (plots (P i) h) (plots (Q i) h)) :
    FiniteSlot.Look (stripAt (first σ) j.val) (X.array.plot i) (Y.array.plot i) := by
  rw [←H.start i]
  exact X.finite_strip Y i j.val (by rw [H.axes];exact j.property) v

end Uniform
end Boxes

end HaefligerThurston.Fourier.Slot
