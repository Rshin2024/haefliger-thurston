import FourierSlotExterior
/-!
# The actual slit diagram including finite exceptional coordinates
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



variable [Nonempty ι] {O : Type}


def full (β : ThinArray.Weight I) (σ : Localize.Label ι N) (i : ι)
    (v : assignment I σ) (p : O→Base σ) :
    FiniteSlot.Full I (Space ι) (Key σ) O (Rect.action (Model σ β)) where
  room _ := rooms σ.walls (first σ) (Base σ)
  seam _ := line σ
  sheet j _ := stripAt (first σ) (p j).val
  apart _ _ _ h := seam_out (included h)
  inside j _ := strip (p j).property
  tail := Rect.equations (pieces I σ) (views i) v β (defaultWidth I σ) p
  represents X F := represent X F
  base n := base _ _ n
  exists_rep X := exists_rep X
  congr := eventual
  sample h v := sample h v
  equal := equal_iff
  compact h g v' := compact_mark (i:=i) (v:=v) h g v'
  selected j _ _ _ _ _ h g e := selected_mark (j:=p j) h g e

lemma tail_lower {p : ℕ} (β : ThinArray.Weight I) (σ : Localize.Label ι N)
    (i : ι) (v : assignment I σ) (f : O→Base σ)
    (hp : 0<p) (low : Family.Low I (Free ({i}:Set ι)) p) (hn : n<p) :
    (full β σ i v f).tail.Fills n :=
  Rect.fills (pieces I σ) (views i) v β (defaultWidth I σ) f
    (room_bound I σ) (fun _ _ => le_rfl) hp low hn

lemma top {p : ℕ} {Z : Type} [Finite Z] (β : ThinArray.Weight I)
    (σ : Localize.Label ι N) (i : ι) (v : assignment I σ) (f : O→Base σ)
    (hp : 0<p) (low : Family.Low I (Free ({i}:Set ι)) p)
    (H : O→AddSubgroup (FreeAbelianGroup Z)) (k : O) (h : H k=⊤) :
    Subsingleton ((((full β σ i v f).tail.domain H).C).H p) :=
  Rect.selected_one (pieces I σ) (views i) v β (defaultWidth I σ) f
    (room_bound I σ) (fun _ _ => le_rfl) hp low H k h

end Boxes

end HaefligerThurston.Fourier.Slot
