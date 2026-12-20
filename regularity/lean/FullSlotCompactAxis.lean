import FullSlotCompactProduct

/-!
# First-axis detection for compact product cycles
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot.Test
open Placement.Linear (Model)
open Placement.Linear.Model Refinement Set Filter FreeAbelianGroup Assembly
open ThinArray.Slit (Included)

variable {M : Model} {A : Action M} {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n : ℕ} {U : Set E} {T : Test A} {z : Col W (slots E M)}

theorem split_axis (low : Basis.AcyclicBelow (Interior.space U).complex (n+1))
    (hz : ∀ w, z w ∈ ((mark U).product T).source.fit (n+1))
    (hd : (slots E M).d.comp z = 0)
    (he : ∀ w, (factor (FiniteSlot.model E) M).second.linear (z w) = 0) :
    ∃ x ∈ (core W M U).fit (n+1), ∃ v : Col W (slots E M),
      (∀ w, v w ∈ ((mark U).product T).source.fit (n+2)) ∧
      (∀ w, (factor (FiniteSlot.model E) M).second.linear (v w) = 0) ∧
      (slots E M).d.comp v = z-x := by
  let F := factor (Interior.space U) T.active.model
  obtain ⟨y,hy,rfl⟩ := pair_lift hz
  have dy (w) : (T.inside U).d (y w) = 0 := by
    apply T.pair_inj U
    rw [← Map.commute,map_zero]
    exact DFunLike.congr_fun hd w
  have ey (w) : F.second.linear (y w) = 0 := by
    apply T.active_inj
    rw [← pair_second,map_zero]
    exact he w
  let q := F.first.linear.comp y
  refine ⟨(anchor M U).linear.comp q,⟨q,fun w => F.first.grade (hy w),rfl⟩,
    (T.pairInto U).linear.comp (F.fill.comp y),
    fun w => pair_mem (F.fill_grade ((T.inside U).grade_le _ (hy w))),?_,?_⟩
  · intro w
    change (factor (FiniteSlot.model E) M).second.linear
      ((T.pairInto U).linear (F.fill (y w))) = 0
    rw [pair_second]
    exact (congrArg T.active.inclusion.linear (F.fill_sides (y w)).2).trans (map_zero _)
  apply AddMonoidHom.ext
  intro w
  change (slots E M).d ((T.pairInto U).linear (F.fill (y w))) =
    (T.pairInto U).linear (y w) - (anchor M U).linear (F.first.linear (y w))
  rw [← pair_axis T,← map_sub,Map.commute,
    F.axis_formula low (hy w) (dy w),ey,map_zero,sub_zero]

end HaefligerThurston.FiniteSlot.Test
