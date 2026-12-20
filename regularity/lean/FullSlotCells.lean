import FullSlotLayers
import FourierSlotSelected

/-!
# Restoration over the disconnected rectangular cofinite model

Finite representatives may be in a different Euclidean chart. The
only link to the cofinite chart is the Full representation interface.
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot.Full
open Placement.Linear (ordinary)
open ThinArray ThinArray.Slit FreeAbelianGroup Assembly
open ThinArray.Sheet (E slab)
open Fourier.Slot.Rect (equations)

variable {I D J P K Q H O W F G : Type} [Fintype J] [DecidableEq J] [Fintype K]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {n p : ℕ} {R : Cells I K J}
  {B : H → Coordinates I (E D J P) (ℝ × Q)} {j : H}
  {a : Weight I} {L : I → J → ℝ} {f : O → J}
  {X : Full I F G O (Fourier.Slot.Rect.action (R.model a D P L))}

omit [FiniteDimensional ℝ F] in
lemma cell_inputs (t : X.tail = equations R B j a L f)
    (h : R.Bounded) (hL : ∀ i l, 1 ≤ L i l) (hp : 0 < p) (low : Family.Low I Q p) :
    (∀ i, 0 < i → i < p → X.tail.Fills i) ∧
    Computes X.tail.compact.source X.tail.compact.target p := by
  rw [t]
  exact ⟨fun _ _ hn => Fourier.Slot.Rect.fills R B j a L f h hL hp low hn,
    FiniteSlot.Layers.computes _ _ (R.within B j a L) (R.resolve B j a hp low) hp⟩

variable [Finite G] [Finite O]

theorem cell_comparison (t : X.tail = equations R B j a L f)
    (h : R.Bounded) (hL : ∀ i l, 1 ≤ L i l) (hp : 0 < p)
    (e : Basis.AcyclicBelow (ordinary F).complex p) (low : Family.Low I Q p) :
    Computes X.tests.compact.source X.tests.compact.target p :=
  comparison e (cell_inputs t h hL hp low).1 (cell_inputs t h hL hp low).2

theorem cell_lower (t : X.tail = equations R B j a L f)
    (h : R.Bounded) (hL : ∀ i l, 1 ≤ L i l) (hp : 0 < p)
    (e : Basis.AcyclicBelow (ordinary F).complex p) (low : Family.Low I Q p) (hn : n < p) :
    X.tests.Fills n := fills e (cell_inputs t h hL hp low).1 hn

theorem cell_selected [Finite W] (t : X.tail = equations R B j a L f)
    (h : R.Bounded) (hL : ∀ i l, 1 ≤ L i l) (hp : 0 < p)
    (e : Basis.AcyclicBelow (ordinary F).complex p) (low : Family.Low I Q p)
    (V : O → AddSubgroup (FreeAbelianGroup W)) (k : O) (ht : V k = ⊤) :
    Subsingleton ((X.tests.domain V).C.H p) := by
  apply selected_vanish e (cell_inputs t h hL hp low).1 _ k ht
  rw [t]
  exact Fourier.Slot.Rect.selected_one R B j a L f h hL hp low V k ht

theorem cell_comparison_two (t : X.tail = equations R B j a L f)
    (h : R.Bounded) (hL : ∀ i l, 1 ≤ L i l) :
    Computes X.tests.compact.source X.tests.compact.target 2 :=
  cell_comparison t h hL (by decide) (ordinary_low_two F) (fun b => ThinArray.below_two b _ _)

theorem cell_selected_two [Finite W] (t : X.tail = equations R B j a L f)
    (h : R.Bounded) (hL : ∀ i l, 1 ≤ L i l)
    (V : O → AddSubgroup (FreeAbelianGroup W)) (k : O) (ht : V k = ⊤) :
    Subsingleton ((X.tests.domain V).C.H 2) :=
  cell_selected t h hL (by decide) (ordinary_low_two F) (fun b => ThinArray.below_two b _ _) V k ht

end HaefligerThurston.FiniteSlot.Full
