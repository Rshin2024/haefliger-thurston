import ReindexZone

/-! Every exterior test and single direction test pulls through
reindexing with exactly the same witnesses at retained slots. -/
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

variable {f} (Z) (k : f.Matches s t)

variable {x y : (atIndex Z s).Entry a n}

lemma physical {U : Region a (Boxes.Ports Z.tag)} {V : Region b (Boxes.Ports Z.tag)}
    (e : ∀ w R, 0 ≤ R → ∀ i j, f.idx j = some i → U.zone w R i ⊆ V.zone (f.lift w) R j)
    (d : Physical (X:=(atIndex Z s).model a) U x.germ y.germ) :
    Physical (X:=(atIndex Z t).model b) V
      (f.entry Z s t x).germ (f.entry Z s t y).germ :=
  (f.sends Z s x).physical (f.sends Z s y)
    ((atIndex Z s).reads_spec a x) ((atIndex Z s).reads_spec a y)
    ((atIndex Z t).reads_spec b (f.entry Z s t x)) ((atIndex Z t).reads_spec b (f.entry Z s t y)) e d

include k in
lemma compact (d : ((atIndex Z s).full a).tests.compact.same x y) :
    ((atIndex Z t).full b).tests.compact.same (f.entry Z s t x) (f.entry Z s t y) := by
  let X := atIndex Z s
  let Y := atIndex Z t
  refine ⟨?_,?_⟩
  · change (Y.full b).tail.compact.same _ _
    rw [Y.tail_direction b (direction Z k X.chosen)]
    obtain ⟨g,h⟩ := d.1
    exact ⟨g.image (direction Z k),physical Z (area_le Z k X.chosen g) h⟩
  intro j
  cases r : f.idx j with
  | some i => rw [f.entry_hit _ _ _ _ r,f.entry_hit _ _ _ _ r];exact d.2 i
  | none =>
    rw [f.entry_miss _ _ _ _ r,f.entry_miss _ _ _ _ r]
    exact (FiniteSlot.Marked.equiv _).refl _

lemma sheet (l : Z.selectedAxis)
    (d : (((atIndex Z s).full a).tests.sheet l).same x y) :
    (((atIndex Z t).full b).tests.sheet l).same (f.entry Z s t x) (f.entry Z s t y) := by
  refine ⟨physical Z (fun _ _ _ _ _ _ => Set.Subset.rfl) d.1,?_⟩
  intro j
  cases r : f.idx j with
  | some i => rw [f.entry_hit _ _ _ _ r,f.entry_hit _ _ _ _ r];exact d.2 i
  | none =>
    rw [f.entry_miss _ _ _ _ r,f.entry_miss _ _ _ _ r]
    exact (FiniteSlot.Look.equiv _).refl _

include k in
theorem respects : FiniteSlot.Preserves ((atIndex Z s).full a).tests
    ((atIndex Z t).full b).tests (f.transform Z s t) :=
  ⟨fun h => compact Z k h,fun l {_ _ _} h => sheet Z l h⟩

end Reindex
end HaefligerThurston.Receipt
