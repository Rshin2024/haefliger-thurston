import ReindexEntry

/-! Extend admissible axes along a reindexing. Every finite list
of strip directions transfers with its original thickness. -/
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

def direction (k : f.Matches s t) (u : (atIndex Z s).allowed) : (atIndex Z t).allowed := by
  let d := fun j => f.use u.val.axis ((atIndex Z t).chosen.val.axis j) j
  have h (j) : (d j).vector ∈ Z.axes (t j) := by
    unfold d
    cases r : f.idx j with
    | none => rw [f.miss r];exact (atIndex Z t).chosen.property j
    | some i => rw [f.hit r,←k i j r];exact u.property i
  exact ⟨⟨d,fun j => Z.passive (t j) _ (h j)⟩,h⟩

omit [DecidableEq ι] [Nonempty ι] in
lemma axis (u : (atIndex Z s).allowed) {i : I} {j : J} (r : f.idx j = some i) :
    (direction Z k u).val.axis j = u.val.axis i := f.hit r _ _

omit [Nonempty ι] in
lemma sight (u : (atIndex Z s).allowed) {i : I} {j : J} (r : f.idx j = some i) :
    ((atIndex Z t).coordinates (direction Z k u)).e j = ((atIndex Z s).coordinates u).e i := by
  change Boxes.probe Z.reserved ((direction Z k u).val.axis j) Z.index =
    Boxes.probe Z.reserved (u.val.axis i) Z.index
  rw [axis Z k u r]

def area (X : Stage ι I) (a : Weight I) (u : X.allowed) (d : Finset X.allowed) :=
  ((X.cells.layers X.coordinates u a).patch d).area

omit [Nonempty ι] in
lemma area_le (u : (atIndex Z s).allowed) (d : Finset (atIndex Z s).allowed)
    (w : Witness a) (R : ℝ) (h : 0 ≤ R) (i : I) (j : J) (r : f.idx j = some i) :
    (area (atIndex Z s) a u d).zone w R i ⊆
    (area (atIndex Z t) b (direction Z k u) (d.image (direction Z k))).zone (f.lift w) R j := by
  intro z hz
  let X := atIndex Z s
  let Y := atIndex Z t
  obtain ⟨c,hc,hw,hv⟩ := (X.cells.zone_iff X.coordinates u X.centered d w R h i z).mp hz
  apply (Y.cells.zone_iff Y.coordinates _ Y.centered _ _ R h j z).mpr
  refine ⟨c,hc,hw,?_⟩
  rw [f.same _ r]
  rcases hv with hv|⟨v,hv,g⟩
  · left
    rw [sight Z k u r]
    exact hv
  right
  refine ⟨_,Finset.mem_image_of_mem (direction Z k) hv,?_⟩
  rw [sight Z k v r]
  exact g

end Reindex
end HaefligerThurston.Receipt
