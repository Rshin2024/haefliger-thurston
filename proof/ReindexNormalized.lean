import ReindexTests

/-! Compact, selected, and normalized tests on the transformed entries. -/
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

open HaefligerThurston.Vertical
lemma direction_test (u : (atIndex Z s).allowed)
    {x : (atIndex Z s).Entry a n} (h : ((atIndex Z s).directionTest a u).active.fits x) :
    ((atIndex Z t).directionTest b (direction Z k u)).active.fits (f.entry Z s t x) := by
  let X := atIndex Z s
  let Y := atIndex Z t
  obtain ⟨d,l⟩ := (X.direction_iff a u x).mp h
  apply (Y.direction_iff b _ _).mpr
  refine ⟨?_,?_⟩
  · have g := physical Z (t:=t) (x:=x) (y:=(X.modelOf a).base n) (area_le Z k u ∅) d
    rw [Finset.image_empty] at g
    have p : f.entry Z s t ((X.modelOf a).base n) = (Y.modelOf b).base n :=
      (f.transform Z s t).based n
    rw [p] at g
    exact g
  intro j
  cases e : f.idx j with
  | some _ => rw [entry_hit _ _ _ _ _ e];exact l _
  | none =>
    rw [entry_miss _ _ _ _ _ e]
    exact ((Y.direction_iff b _ _).mp ((Y.directionTest b (direction Z k u)).active.base n)).2 j

include k in
lemma normalized_fit {x : (atIndex Z s).chains a}
    (g : x ∈ (normalized ((atIndex Z s).full a).tests).fit n) :
    (f.transform Z s t).linear x ∈ (normalized ((atIndex Z t).full b).tests).fit n := by
  have h := respects Z k
  obtain ⟨d,g⟩ := normalized_iff.mp g
  obtain ⟨u,v⟩ := (mem_selected _).mp d
  apply normalized_iff.mpr
  refine ⟨(mem_selected _).mpr ⟨FiniteSlot.Test.maps (F:=f.transform Z s t)
    (fun _ _ => h.compact) u,fun j => FiniteSlot.Test.maps (F:=f.transform Z s t)
    (fun _ _ => h.sheet j) (v j)⟩,?_⟩
  exact (Vertical.norm.natural_map _ _).symm.trans (congrArg _ g)

end Reindex
end HaefligerThurston.Receipt
