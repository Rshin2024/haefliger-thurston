import FullSlotLift

/-!
# The complementary slots form a retract of the full model

Lower-degree simultaneous filling passes to this retract. Thus
induction can be taken over degree with the index set held fixed.
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot.Full
open Placement.Linear (Model)
open Placement.Linear.Model Refinement Set Filter FreeAbelianGroup

variable {M : Model} {A : Action M} {I E B J W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (D : Full I E B J A) (i : I) {n : ℕ}

def others : Sector D.action where
  fits x := x.slot i = Plot.base
  base _ := rfl
  sample := by
    intro n m x h v
    change (x.slot i).pull v = _
    rw [h,Plot.pull_base]

def omitAt : Map D.model (D.others i).model where
  f x := ⟨(D.clear {i}).f x,D.mask_in _ _ (Finset.mem_singleton_self i)⟩
  based _ := Subtype.ext ((D.clear {i}).based _)
  pull x f := Subtype.ext ((D.clear {i}).pull x f)

lemma omit_inclusion (x : (D.others i).model.obj n) :
    (D.omitAt i).f ((D.others i).inclusion.f x) = x := by
  apply Subtype.ext
  apply Entry.ext
  intro j
  by_cases h : j = i
  · subst j
    exact (D.mask_in {i} x.val (Finset.mem_singleton_self _)).trans x.property.symm
  exact D.mask_out _ x.val (mt Finset.mem_singleton.mp h)

lemma restore_omit (z : D.model.A) :
    (D.others i).inclusion.linear ((D.omitAt i).linear z) = (D.clear {i}).linear z := by
  apply on_gen (f:=(D.others i).inclusion.linear.comp (D.omitAt i).linear)
  intro k x
  rw [AddMonoidHom.comp_apply,Map.linear_gen,Map.linear_gen,Map.linear_gen]
  rfl

lemma omit_zero {z : Col W D.model} (e : (D.clear {i}).linear.comp z = 0) :
    (D.omitAt i).linear.comp z = 0 := by
  apply AddMonoidHom.ext
  intro w
  have inj : Function.Injective (D.others i).inclusion.linear := linear_injective _
    (fun _ _ _ h => Subtype.ext h)
  apply inj
  rw [AddMonoidHom.comp_apply,D.restore_omit,AddMonoidHom.zero_apply,map_zero]
  exact DFunLike.congr_fun e w

def rest : Equations (D.others i).action J where
  compact := (D.others i).limit D.tests.compact
  sheet j := (D.others i).limit (D.tests.sheet j)

lemma inclusion_keeps : Preserves (D.rest i) D.tests (D.others i).inclusion :=
  ⟨fun h => h,fun _ {_ _ _} h => h⟩

lemma omit_keeps : Preserves D.tests (D.rest i) (D.omitAt i) :=
  ⟨fun h => (D.keeps {i}).compact h,fun j {_ _ _} h => (D.keeps {i}).sheet j h⟩

theorem rest_fills (h : D.tests.Fills n) : (D.rest i).Fills n :=
  (D.omit_keeps i).retract _ (D.inclusion_keeps i) (fun _ x => D.omit_inclusion i x) h

def oneSlot : System (D.others i).action E J where
  tail := D.rest i
  seam := D.seam i
  sheet j := D.sheet j i

lemma allows : (D.oneSlot i).Allows (D.room i).total :=
  ⟨D.apart i,fun j => D.inside j i⟩

def split : Map D.model (slots E (D.others i).model) where
  f x := (x.slot i,(D.omitAt i).f x)
  based _ := Prod.ext rfl ((D.omitAt i).based _)
  pull x f := Prod.ext rfl ((D.omitAt i).pull x f)

end HaefligerThurston.FiniteSlot.Full
