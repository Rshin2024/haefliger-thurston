import FourierSlotEntry
import FullSlotVanish
/-!
# Actual lower and selected vanishing with finite exceptions restored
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


variable {p : ℕ}

theorem full_lower [Finite O] (β : ThinArray.Weight I)
    (σ : Localize.Label ι N) (i : ι) (v : assignment I σ) (f : O→Base σ)
    (hp : 0<p) (low : Family.Low I (Free ({i}:Set ι)) p)
    (ordinary : Assembly.Basis.AcyclicBelow (Placement.Linear.ordinary (Space ι)).complex p)
    (hn : n<p) : (full β σ i v f).tests.Fills n :=
  FiniteSlot.Full.fills ordinary
    (fun _ _ ht => tail_lower β σ i v f hp low ht) hn

theorem full_top [Finite O] {Z : Type} [Finite Z] (β : ThinArray.Weight I)
    (σ : Localize.Label ι N) (i : ι) (v : assignment I σ) (f : O→Base σ)
    (hp : 0<p) (low : Family.Low I (Free ({i}:Set ι)) p)
    (ordinary : Assembly.Basis.AcyclicBelow (Placement.Linear.ordinary (Space ι)).complex p)
    (H : O→AddSubgroup (FreeAbelianGroup Z)) (k : O) (h : H k=⊤) :
    Subsingleton ((((full β σ i v f).tests.domain H).C).H p) :=
  FiniteSlot.Full.selected_vanish ordinary (fun _ _ ht => tail_lower β σ i v f hp low ht)
    (top β σ i v f hp low H k h) _ h

theorem full_two [Finite O] (β : ThinArray.Weight I)
    (σ : Localize.Label ι N) (i : ι) (v : assignment I σ) (f : O→Base σ)
    (hn : n<2) : (full β σ i v f).tests.Fills n :=
  full_lower β σ i v f (by decide) (fun _ => ThinArray.below_two _ _ _) (FiniteSlot.ordinary_low_two _) hn

theorem full_two_top [Finite O] {Z : Type} [Finite Z] (β : ThinArray.Weight I)
    (σ : Localize.Label ι N) (i : ι) (v : assignment I σ) (f : O→Base σ)
    (H : O→AddSubgroup (FreeAbelianGroup Z)) (k : O) (h : H k=⊤) :
    Subsingleton ((((full β σ i v f).tests.domain H).C).H 2) :=
  full_top β σ i v f (by decide : 0<2) (fun _ => ThinArray.below_two _ _ _)
    (FiniteSlot.ordinary_low_two _) H k h

end Boxes

end HaefligerThurston.Fourier.Slot
