import FullSlotUnselected

/-!
# Compact labels in a one-slot product
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot
open Placement.Linear (Model)
open Placement.Linear.Model Refinement Set Filter FreeAbelianGroup Assembly
open ThinArray.Slit (Included)

variable {M : Model} {A : Action M} {I E B J W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n p : ℕ} {U : Set E} {T : Test A}

namespace Test

abbrev inside (U : Set E) (T : Test A) := both (Interior.space U) T.active.model

def pairInto (U : Set E) (T : Test A) : Map (T.inside U) (slots E M) where
  f x := (x.1.val,x.2.val)
  based _ := rfl
  pull _ _ := rfl

lemma pair_inj (U : Set E) (T : Test A) : Function.Injective (T.pairInto U).linear :=
  linear_injective _ (fun _ _ _ h =>
    Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h)))

lemma active_inj (T : Test A) : Function.Injective T.active.inclusion.linear :=
  linear_injective _ (fun _ _ _ h => Subtype.ext h)

lemma product_active (U : Set E) (T : Test A) (x : (slots E M).obj n) :
    ((mark U).product T).active.fits x ↔ Inner U x.1 ∧ T.active.fits x.2 :=
  and_congr_left' marked_base

lemma pair_mem {z : (T.inside U).A} (h : z ∈ (T.inside U).grade n) :
    (T.pairInto U).linear z ∈ ((mark U).product T).source.fit n := by
  refine ⟨(T.pairInto U).grade h,?_⟩
  apply map_of_span _ ((T.inside U).grade_le _ h)
  rintro _ ⟨x,rfl⟩
  rw [Map.linear_gen]
  exact span_gen (M:=slots E M) (P:=((mark U).product T).active.fits)
    ((product_active _ _ _).mpr ⟨x.1.property,x.2.property⟩)

lemma pair_lift {z : Col W (slots E M)} (h : ∀ w, z w ∈ ((mark U).product T).source.fit n) :
    ∃ v : Col W (T.inside U), (∀ w, v w ∈ (T.inside U).grade n) ∧ (T.pairInto U).linear.comp v = z := by
  apply lift_columns_on_span _ (fun w => (h w).1) (fun w => (h w).2)
  intro x hx
  obtain ⟨hx,hy⟩ := (product_active U T _).mp hx
  exact ⟨(⟨_,hx⟩,⟨_,hy⟩),rfl⟩

lemma pair_second (z : (T.inside U).A) :
    (factor (FiniteSlot.model E) M).second.linear ((T.pairInto U).linear z) =
    T.active.inclusion.linear ((factor (Interior.space U) T.active.model).second.linear z) := by
  apply on_gen (M:=T.inside U)
    (f:=(factor (FiniteSlot.model E) M).second.linear.comp (T.pairInto U).linear)
    (g:=T.active.inclusion.linear.comp (factor (Interior.space U) T.active.model).second.linear)
  intro k x
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,Map.linear_gen,Map.linear_gen,
    Map.linear_gen,Map.linear_gen]
  rfl

lemma pair_axis (T : Test A) (z : (Interior.space U).A) :
    (T.pairInto U).linear ((factor (Interior.space U) T.active.model).axis₁.linear z) =
    (anchor M U).linear z := by
  apply on_gen (f:=(T.pairInto U).linear.comp (factor _ T.active.model).axis₁.linear)
  intro k x
  rw [AddMonoidHom.comp_apply,Map.linear_gen,Map.linear_gen,Map.linear_gen]
  rfl

lemma core_support (T : Test A) {z : Col W (slots E M)} (h : z ∈ (core W M U).fit n) :
    ∀ w, z w ∈ ((mark U).product T).source.fit n := by
  obtain ⟨a,b⟩ := core_iff.mp h
  intro w
  refine ⟨a w,span_mono ?_ (b w)⟩
  intro x hx
  exact (product_active _ _ _).mpr ⟨hx.1,by rw [hx.2];exact T.active.base _⟩

end Test
end HaefligerThurston.FiniteSlot
