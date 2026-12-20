import ReindexPhysical
import FullSlotMaskMarks

/-! The same vertical object on any family of positions. -/
noncomputable section
namespace HaefligerThurston.Receipt
open Rapid Filter Real Set Metric ThinArray ThinArray.Slit
open scoped Classical ContDiff RealInnerProductSpace
open AffinePlot (Point last)
open Placement.Linear (Relabel)
variable {I J K E F : Type} {a : Weight I} {b : Weight J}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ}

open Smooth Fourier Fourier.Slot Fourier.Vertical
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {Z : Stage ι K} {s : I → K} {t : J → K}

namespace Reindex
variable (f : Reindex a b)

def atIndex (Z : Stage ι K) (s : I → K) : Stage ι I where
  N := Z.N
  tag := Z.tag
  covers := Z.covers
  flags := Z.flags
  selected := Z.selected
  axes i := Z.axes (s i)
  free i := Z.free (s i)
  passive i := Z.passive (s i)
  index := Z.index

def Matches (s : I → K) (t : J → K) := ∀ i j, f.idx j = some i → s i = t j

variable (Z s t)

def plots (x : (atIndex Z s).Entry a n) (j : J) : FiniteSlot.Plot (Space ι) n :=
  f.use x.slot FiniteSlot.Plot.base j

def fields (x : (atIndex Z s).Entry a n) (j : J) (p : Point n) (z : Boxes.Ports Z.tag) :=
  Boxes.observation Z.tag ((f.plots Z s x j).val p) z

lemma sends (x : (atIndex Z s).Entry a n) :
    f.Sends ((atIndex Z s).reads a x) (f.fields Z s x) := by
  constructor
  · intro i j h
    unfold fields plots
    rw [f.hit h]
    rfl
  intro j h p z
  unfold fields plots
  rw [f.miss h]
  exact (Boxes.frame _).apply_symm_apply z

lemma represented (x : (atIndex Z s).Entry a n) :
    ∃ y : ((atIndex Z t).model b).Plot n, Boxes.represent y (f.plots Z s x) := by
  have d : ∀ i j, f.idx j = some i → Boxes.tests J Z.tag j ⊆ Boxes.tests I Z.tag i :=
    fun _ _ _ => Set.Subset.rfl
  apply (f.sends Z s x).realize d ((atIndex Z s).reads_spec a x)
  intro j z
  unfold fields
  rw [(f.plots Z s x j).based]
  exact (Boxes.frame _).apply_symm_apply z

end Reindex
end HaefligerThurston.Receipt
