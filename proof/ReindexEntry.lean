import ReindexStage

/-! The label and chain maps on vertical observations. -/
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

open Placement.Linear.Model
variable (Z s t)

def entry (x : (atIndex Z s).Entry a n) : (atIndex Z t).Entry b n where
  germ := (f.represented Z s t x).choose
  slot := f.plots Z s x
  rep := (f.represented Z s t x).choose_spec
  allowed j := by
    unfold plots
    cases e : f.idx j with
    | some i => rw [f.hit e];exact x.allowed i
    | none =>
      rw [f.miss e]
      exact (FiniteSlot.periodic (Boxes.line Z.tag)).base n

lemma entry_hit (x : (atIndex Z s).Entry a n) {j : J} {i : I} (h : f.idx j = some i) :
    (f.entry Z s t x).slot j = x.slot i := f.hit h _ _

lemma entry_miss (x : (atIndex Z s).Entry a n) {j : J} (h : f.idx j = none) :
    (f.entry Z s t x).slot j = FiniteSlot.Plot.base := f.miss h _ _

def transform : Placement.Linear.Model.Map ((atIndex Z s).modelOf a) ((atIndex Z t).modelOf b) where
  f := f.entry Z s t
  based n := by
    apply FiniteSlot.Full.Entry.ext
    intro j
    cases e : f.idx j with
    | some _ => exact f.entry_hit Z s t _ e
    | none => exact f.entry_miss Z s t _ e
  pull x v := by
    apply FiniteSlot.Full.Entry.ext
    intro j
    change _ = ((f.entry Z s t x).slot j).pull (AffinePlot.corner ∘ v)
    cases e : f.idx j with
    | some _ => rw [f.entry_hit _ _ _ _ e,f.entry_hit _ _ _ _ e];rfl
    | none =>
      rw [f.entry_miss _ _ _ _ e,f.entry_miss _ _ _ _ e]
      exact ((FiniteSlot.model (Space ι)).base_pull v).symm

lemma on_red (x : (atIndex Z s).Entry a n) :
    ((atIndex Z t).full b).evaluate ((f.transform Z s t).linear
      (red (M:=(atIndex Z s).modelOf a) x)) =
      f.act (((atIndex Z s).full a).evaluate (red (M:=(atIndex Z s).modelOf a) x)) := by
  rw [Map.linear_red]
  funext j
  change (((atIndex Z t).full b).atSlot j).linear (red _) = f.use _ 0 j
  rw [Map.linear_red]
  cases e : f.idx j with
  | some i =>
    rw [f.hit e]
    change _ = (((atIndex Z s).full a).atSlot i).linear (red _)
    rw [Map.linear_red]
    exact congrArg (red (M:=FiniteSlot.model (Space ι))) (f.entry_hit Z s t x e)
  | none =>
    rw [f.miss e]
    exact (congrArg (red (M:=FiniteSlot.model (Space ι))) (f.entry_miss Z s t x e)).trans
      (red_base _ n)

lemma on_grade {x : (atIndex Z s).chains a} (hx : x ∈ ((atIndex Z s).modelOf a).grade n) :
    ((atIndex Z t).full b).evaluate ((f.transform Z s t).linear x) =
      f.act (((atIndex Z s).full a).evaluate x) := by
  apply Refinement.eq_of_span (f:=((atIndex Z t).full b).evaluate.comp (f.transform Z s t).linear)
    (g:=f.act.comp ((atIndex Z s).full a).evaluate) _ hx
  rintro _ ⟨x,rfl⟩
  exact f.on_red _ _ _ x

end Reindex
end HaefligerThurston.Receipt
