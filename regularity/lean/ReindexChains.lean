import ReindexNormalized

/-! The actual projected homomorphisms. All formulas are pointwise,
including the zero slots of an identity extension. -/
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

open Assembly HaefligerThurston.Vertical

lemma acts {G : Type} [AddCommGroup G] (f : Reindex a b) (d : G →+ G) (z : I → G) :
    (fun j => d (f.act z j)) = f.act (fun i => d (z i)) := by
  funext j
  change d (f.use z 0 j) = f.use _ 0 j
  cases e : f.idx j with
  | none => rw [f.miss e,f.miss e,map_zero]
  | some _ => rw [f.hit e,f.hit e]

def signedMap (k : f.Matches s t) :
    ChainMap ((atIndex Z s).signedSlots a).Q ((atIndex Z t).signedSlots b).Q where
  f := f.act
  grade := by
    rintro n _ ⟨z,hz,rfl⟩
    exact ⟨_,normalized_fit Z k hz,
      on_grade Z s t f ((normalized ((atIndex Z s).full a).tests).small n hz)⟩
  commute _ z _ := acts f (FiniteSlot.model (Space ι)).d z

def relativeMap (k : f.Matches s t) :
    ChainMap ((atIndex Z s).compactSlots a).Q ((atIndex Z t).compactSlots b).Q where
  f := f.act
  grade := by
    rintro n _ ⟨z,hz,rfl⟩
    exact ⟨_,FiniteSlot.Test.maps (F:=f.transform Z s t) (fun _ _ => (respects Z k).compact) hz,
      on_grade Z s t f (((atIndex Z s).compact a).small n hz)⟩
  commute _ z _ := acts f (FiniteSlot.model (Space ι)).d z

def narrowMap (k : f.Matches s t) (u : (atIndex Z s).allowed) :
    ChainMap ((atIndex Z s).directionSlots a u).Q
      ((atIndex Z t).directionSlots b (direction Z k u)).Q where
  f := f.act
  grade := by
    rintro n _ ⟨z,hz,rfl⟩
    let A := (atIndex Z s).directionTest a u
    let B := (atIndex Z t).directionTest b (direction Z k u)
    have h : (f.transform Z s t).linear z ∈ B.source.fit n := by
      apply A.map_source B _ _ hz
      intro x hx
      exact direction_test Z k u hx
    exact ⟨_,h,on_grade Z s t f (A.source.small n hz)⟩
  commute _ z _ := acts f (FiniteSlot.model (Space ι)).d z

end Reindex
end HaefligerThurston.Receipt
