import FullSlotInitial

/-!
# A single distinguished strip computes compact and relative homology

The finite slots still have arbitrary compact support in their own
reserved regions. The additional strip condition is cofinite.
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot.Full
open Placement.Linear (ordinary)
open ThinArray ThinArray.Slit FreeAbelianGroup Assembly
open ThinArray.Sheet (E)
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

def strip (X : Full I F G O (Fourier.Slot.Rect.action (R.model a D P L)))
    (B : H → Coordinates I (E D J P) (ℝ × Q)) (j : H) :=
  X.restrict (FiniteSlot.Layers.initial (R.layers B j a) (R.model a D P L))

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ Q] in
lemma strip_iff (x : X.Entry n) : (X.strip B j).active.fits x ↔
    Physical ((R.layers B j a).patch ∅).area x.germ ((R.model a D P L).model.base n) ∧
      ∀ i, Inner (X.room i).total (x.slot i) :=
  X.active_iff _ _

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ Q] in
lemma strip_subtest (t : X.tail = equations R B j a L f) :
    Subtest (FiniteSlot.Layers.initial (R.layers B j a) (R.model a D P L)) X.tail.compact := by
  rw [t]
  exact FiniteSlot.Layers.initial_subtest _ _

variable [Finite G]

theorem strip_to_compact (t : X.tail = equations R B j a L f)
    (hp : 0 < p) (e : Basis.AcyclicBelow (ordinary F).complex p) (low : Family.Low I Q p) :
    Computes (X.strip B j).source X.tests.compact.source p := by
  rw [← X.restrict_compact]
  apply enlargement e (strip_subtest t) (fun _ h => h)
  rw [t]
  apply FiniteSlot.Layers.initial_to_union _ _ (R.within B j a L) hp
  intro n hn h
  exact R.resolve B j a hn (fun b m hm he => low b m hm (he.trans_le h))

variable [Finite O]

theorem strip_comparison (t : X.tail = equations R B j a L f)
    (h : R.Bounded) (hL : ∀ i l, 1 ≤ L i l) (hp : 0 < p)
    (e : Basis.AcyclicBelow (ordinary F).complex p) (low : Family.Low I Q p) :
    Computes (X.strip B j).source X.tests.compact.target p :=
  (strip_to_compact t hp e low).trans (cell_comparison t h hL hp e low)

theorem strip_comparison_two (t : X.tail = equations R B j a L f)
    (h : R.Bounded) (hL : ∀ i l, 1 ≤ L i l) :
    Computes (X.strip B j).source X.tests.compact.target 2 :=
  strip_comparison t h hL (by decide) (ordinary_low_two F) (fun b => ThinArray.below_two b _ _)

end HaefligerThurston.FiniteSlot.Full
