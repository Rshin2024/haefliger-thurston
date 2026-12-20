import ReindexChains

/-! Choose frames on the receiving set and use their actual
restrictions on the sending set. -/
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

open Motion
open Placement.Linear (slots)
variable [FiniteDimensional ℝ F] {e : Space ι ≃L[ℝ] ℝ × F}
    {q : Charts J (Space ι) F} {r : Relabel a b}
    {u : (atIndex Z s).allowed} {p : ℕ}

lemma put_hit (r : Relabel a b) (i : I) : (put r).idx (r.slot i) = some i :=
  r.hit some (fun _ => none) i

lemma put_matches (r : Relabel a b) (h : ∀ i, s i = t (r.slot i)) : (put r).Matches s t := by
  intro i j g
  by_cases v : j ∈ range r.slot
  · obtain ⟨l,rfl⟩ := v
    rw [put_hit] at g
    rw [←Option.some.inj g]
    exact h _
  have k : (put r).idx j = none := r.miss some (fun _ => none) v
  rw [k] at g
  cases g

def restrict (r : Relabel a b) (q : Charts J (Space ι) F) : Charts I (Space ι) F where
  frame i := q.frame (r.slot i)
  C := q.C
  ample := q.ample
  out i := q.out (r.slot i)
  back i := q.back (r.slot i)

omit [FiniteDimensional ℝ F] [Nonempty ι] [DecidableEq ι] in
lemma restricted (k : (put r).Matches s t)
    (h : Aligned q (direction Z k u).val.axis) : Aligned (restrict r q) u.val.axis := by
  refine ⟨fun i => ?_,fun i => h.normal (r.slot i)⟩
  have g := h.axis (r.slot i)
  rw [axis Z k u (put_hit _ _)] at g
  exact g

omit [FiniteDimensional ℝ F] [Nonempty ι] [DecidableEq ι] in
lemma point_formula (r : Relabel a b) (q : Charts J (Space ι) F)
    (z : I → (FiniteSlot.model (Space ι)).A) :
    pointwise q ((put r).act z) = r.zeroExtend (pointwise (restrict r q) z) := by
  rw [put_act]
  funext j
  rw [pointwise_val]
  by_cases h : j ∈ range r.slot
  · obtain ⟨i,rfl⟩ := h
    rw [r.zero_hit,r.zero_hit]
    rfl
  rw [r.zero_miss _ h,r.zero_miss _ h,map_zero,map_zero]

theorem natural_read (k : (put r).Matches s t) (h : Aligned q (direction Z k u).val.axis)
    (x : ((atIndex Z s).directionSlots a u).Q.H n) :
    (read b h).map n ((narrowMap Z k u).map n x) =
      (r.projected ℝ F).map n ((read a (restricted k h)).map n x) := by
  obtain ⟨z,rfl⟩ := ((atIndex Z s).directionSlots a u).Q.cls_surj n x
  simp only [Assembly.ChainMap.map_cls]
  exact congrArg ((slots b ℝ F).Q.cls n) (Subtype.ext (point_formula r q z.val))

end Reindex
end HaefligerThurston.Receipt
