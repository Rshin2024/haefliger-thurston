import FullSlotScalar
import FourierSlotFullTests

/-!
# The compact and one-strip comparisons for the actual slit palettes
-/

noncomputable section
namespace HaefligerThurston.Fourier.Slot.Boxes
open Filter Real Smooth AffinePlot Prefix.Phase
open ThinArray.Slit
open Placement.Linear (ordinary)
open Assembly
open scoped Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {N p n : ℕ} {I O : Type}
  (β : ThinArray.Weight I) (σ : Localize.Label ι N) (i : ι) (v : assignment I σ)
  (f : O → Base σ)

def stripTest := (full β σ i v f).strip (views i) v

lemma stripTest_iff (x : (full β σ i v f).Entry n) :
    (stripTest β σ i v f).active.fits x ↔
    Physical (((pieces I σ).layers (views i) v β).patch ∅).area x.germ
      ((Model σ β).model.base n) ∧
    ∀ l, FiniteSlot.Inner ((full β σ i v f).room l).total (x.slot l) :=
  FiniteSlot.Full.strip_iff x

theorem strip_source (hp : 0 < p) (low : Family.Low I (Free ({i} : Set ι)) p)
    (e : Basis.AcyclicBelow (ordinary (Space ι)).complex p) :
    FiniteSlot.Computes (stripTest β σ i v f).source (full β σ i v f).tests.compact.source p :=
  FiniteSlot.Full.strip_to_compact (X:=full β σ i v f) (R:=pieces I σ)
    (B:=views i) (j:=v) (f:=f) rfl hp e low

variable [Finite O]

theorem full_comparison (hp : 0 < p) (low : Family.Low I (Free ({i} : Set ι)) p)
    (e : Basis.AcyclicBelow (ordinary (Space ι)).complex p) :
    FiniteSlot.Computes (full β σ i v f).tests.compact.source
      (full β σ i v f).tests.compact.target p :=
  FiniteSlot.Full.cell_comparison (X:=full β σ i v f) (R:=pieces I σ)
    (B:=views i) (j:=v) (f:=f) rfl (room_bound I σ) (fun _ _ => le_rfl) hp e low

theorem one_strip (hp : 0 < p) (low : Family.Low I (Free ({i} : Set ι)) p)
    (e : Basis.AcyclicBelow (ordinary (Space ι)).complex p) :
    FiniteSlot.Computes (stripTest β σ i v f).source (full β σ i v f).tests.compact.target p :=
  (strip_source β σ i v f hp low e).trans (full_comparison β σ i v f hp low e)

theorem compact_lower (hp : 0 < p) (low : Family.Low I (Free ({i} : Set ι)) p)
    (e : Basis.AcyclicBelow (ordinary (Space ι)).complex p) (hn : n < p) :
    Subsingleton ((full β σ i v f).tests.compact.source.C.H n) :=
  (full_comparison β σ i v f hp low e).vanish hn.le (full_lower β σ i v f hp low e hn).target

theorem relative_lower (hp : 0 < p) (low : Family.Low I (Free ({i} : Set ι)) p)
    (e : Basis.AcyclicBelow (ordinary (Space ι)).complex p) (hn : n < p) :
    Subsingleton ((full β σ i v f).tests.compact.target.C.H n) :=
  (full_lower β σ i v f hp low e hn).target

theorem full_selected (hp : 0 < p) (low : Family.Low I (Free ({i} : Set ι)) p)
    (e : Basis.AcyclicBelow (ordinary (Space ι)).complex p) (k : O) (hn : n ≤ p) :
    Subsingleton ((full β σ i v f).tests.observed.C.H n) := by
  rcases hn.eq_or_lt with rfl|a
  · apply FiniteSlot.scalar_vanishes
    rw [← FiniteSlot.Equations.all_rows]
    exact full_top β σ i v f hp low e _ k rfl
  exact (full_lower β σ i v f hp low e a).observed

theorem one_strip_two :
    FiniteSlot.Computes (stripTest β σ i v f).source (full β σ i v f).tests.compact.target 2 :=
  one_strip β σ i v f (by decide) (fun _ => ThinArray.below_two _ _ _) (FiniteSlot.ordinary_low_two _)

theorem full_selected_two (k : O) (hn : n ≤ 2) :
    Subsingleton ((full β σ i v f).tests.observed.C.H n) :=
  full_selected β σ i v f (by decide) (fun _ => ThinArray.below_two _ _ _)
    (FiniteSlot.ordinary_low_two _) k hn

end HaefligerThurston.Fourier.Slot.Boxes
