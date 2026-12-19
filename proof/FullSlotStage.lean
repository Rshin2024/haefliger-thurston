import FullSlotDirection
import FourierVerticalStage

/-!
# Vertical comparison for any allowed direction of a slit stage
-/

noncomputable section
namespace HaefligerThurston.Fourier.Vertical.Stage
open Filter Real Smooth AffinePlot
open scoped Classical Topology ContDiff RealInnerProductSpace
open ThinArray ThinArray.Slit Slot Slot.Boxes Assembly
open Placement.Linear (ordinary)
variable {ι I : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {n p : ℕ}
  (X : Stage ι I) (a : Weight I)

def directionTest (u : X.allowed) := (X.full a).strip X.coordinates u

abbrev directionSource (u : X.allowed) := (X.directionTest a u).source

lemma direction_iff (u : X.allowed) (x : X.Entry a n) :
    (X.directionTest a u).active.fits x ↔
      Physical ((X.cells.layers X.coordinates u a).patch ∅).area x.germ
        ((X.model a).model.base n) ∧ ∀ i, FiniteSlot.Inner X.room.total (x.slot i) :=
  FiniteSlot.Full.strip_iff (X:=X.full a) (R:=X.cells) (B:=X.coordinates) (j:=u) x

lemma tail_direction (u : X.allowed) :
    (X.full a).tail = Rect.equations X.cells X.coordinates u a (defaultWidth I X.tag) X.point :=
  FiniteSlot.Layers.equations_same X.centered X.chosen u a _ _

lemma direction_le (u : X.allowed) : Included (X.directionSource a u) (X.supported a) :=
  (X.full a).restrict_mono (FiniteSlot.Full.strip_subtest (X:=X.full a)
    (R:=X.cells) (B:=X.coordinates) (j:=u) (X.tail_direction a u))

theorem compare_compact (hp : 0 < p) (low : Family.Low I (Free ({X.index}:Set ι)) p)
    (e : Basis.AcyclicBelow (ordinary (Space ι)).complex p) :
    FiniteSlot.Computes (X.supported a) (X.compact a) p :=
  FiniteSlot.Full.cell_comparison (X:=X.full a) (R:=X.cells) (B:=X.coordinates)
    (j:=X.chosen) (X.tail_direction a X.chosen) (room_bound I X.tag)
    (fun _ _ => le_rfl) hp e low

theorem compare_direction (u : X.allowed) (hp : 0 < p)
    (low : Family.Low I (Free ({X.index}:Set ι)) p)
    (e : Basis.AcyclicBelow (ordinary (Space ι)).complex p) :
    FiniteSlot.Computes (X.directionSource a u) (X.supported a) p :=
  FiniteSlot.Full.strip_to_compact (X:=X.full a) (R:=X.cells) (B:=X.coordinates)
    (j:=u) (X.tail_direction a u) hp e low

theorem compare_relative (u : X.allowed) (hp : 0 < p)
    (low : Family.Low I (Free ({X.index}:Set ι)) p)
    (e : Basis.AcyclicBelow (ordinary (Space ι)).complex p) :
    FiniteSlot.Computes (X.directionSource a u) (X.compact a) p :=
  (X.compare_direction a u hp low e).trans (X.compare_compact a hp low e)

theorem selected_zero (hp : 0 < p) (low : Family.Low I (Free ({X.index}:Set ι)) p)
    (e : Basis.AcyclicBelow (ordinary (Space ι)).complex p) (j : X.selectedAxis) (hn : n ≤ p) :
    Subsingleton ((X.full a).tests.observed.C.H n) := by
  rcases hn.eq_or_lt with rfl|he
  · apply FiniteSlot.scalar_vanishes
    rw [← FiniteSlot.Equations.all_rows]
    exact FiniteSlot.Full.cell_selected (X:=X.full a) (R:=X.cells) (B:=X.coordinates)
      (j:=X.chosen) (X.tail_direction a X.chosen) (room_bound I X.tag)
      (fun _ _ => le_rfl) hp e low _ j rfl
  exact (FiniteSlot.Full.cell_lower (X:=X.full a) (R:=X.cells) (B:=X.coordinates)
    (j:=X.chosen) (X.tail_direction a X.chosen) (room_bound I X.tag)
    (fun _ _ => le_rfl) hp e low he).observed

theorem relative_zero (hp : 0 < p) (low : Family.Low I (Free ({X.index}:Set ι)) p)
    (e : Basis.AcyclicBelow (ordinary (Space ι)).complex p) (hn : n < p) :
    Subsingleton ((X.compact a).C.H n) :=
  (FiniteSlot.Full.cell_lower (X:=X.full a) (R:=X.cells) (B:=X.coordinates)
    (j:=X.chosen) (X.tail_direction a X.chosen) (room_bound I X.tag)
    (fun _ _ => le_rfl) hp e low hn).target

theorem relative_two (u : X.allowed) :
    FiniteSlot.Computes (X.directionSource a u) (X.compact a) 2 :=
  X.compare_relative a u (by decide) (fun _ => ThinArray.below_two _ _ _)
    (FiniteSlot.ordinary_low_two _)

end HaefligerThurston.Fourier.Vertical.Stage
