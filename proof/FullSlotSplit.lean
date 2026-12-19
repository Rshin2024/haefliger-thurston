import FullSlotOther

/-!
# Exact image and recovery of the one-slot product labels
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot
open Placement.Linear (Model)
open Placement.Linear.Model Refinement Set Filter FreeAbelianGroup

variable {M N : Model} {A : Action M} {C : Action N} {I E B J W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

lemma Test.reflection (T : Test A) (R : Test C) (F : Map M N)
    (e : ∀ k, ∀ x y : M.obj k, R.same (F.f x) (F.f y) → T.same x y)
    {z : M.A} (h : z ∈ M.grade n) (hz : F.linear z ∈ R.ker n) : z ∈ T.ker n := by
  apply T.ker_iff.mpr
  refine ⟨h,ThinArray.Slit.descend_zero (R.project.comp F) T.project.linear ?_ ?_⟩
  · intro k x y he
    rw [Map.linear_gen,Map.linear_gen,(T.project_eq x y).mp
      (e k x y ((R.project_eq _ _).mpr he))]
  rw [Map.comp_linear]
  exact (R.ker_iff.mp hz).2

lemma lift_columns_on_span (F : Map M N) {z : Col W N} {P : N.obj n → Prop}
    (h : ∀ w, z w ∈ N.grade n) (hz : ∀ w, z w ∈ span N n P) (e : ∀ x, P x → ∃ y, F.f y = x) :
    ∃ v : Col W M, (∀ w, v w ∈ M.grade n) ∧ F.linear.comp v = z := by
  choose y hy ey using fun i : W => lift_on_span F (h (of i)) (hz (of i)) e
  refine ⟨lift y,fun w => on_columns (z:=lift y) (D:=M.grade n)
    (fun i => by rw [lift_apply_of];exact hy i) w,?_⟩
  apply FreeAbelianGroup.lift_ext
  intro i
  rw [AddMonoidHom.comp_apply,lift_apply_of]
  exact ey i

namespace Full

variable (D : Full I E B J A) (i : I)

lemma split_inj : Function.Injective (D.split i).linear := by
  apply linear_injective
  intro n x y e
  apply Entry.ext
  intro j
  by_cases h : j = i
  · subst j
    exact congrArg Prod.fst e
  have eq := congrArg (fun a : (slots E (D.others i).model).obj n => a.2.val.slot j) e
  have he : j ∉ ({i} : Finset I) := mt Finset.mem_singleton.mp h
  exact (D.mask_out {i} x he).symm.trans (eq.trans (D.mask_out {i} y he))

lemma split_image (x : (slots E (D.others i).model).obj n) (h : (periodic (D.seam i)).fits x.1) :
    ∃ y, (D.split i).f y = x := by
  classical
  let y : D.Entry n := {
    germ := x.2.val.germ
    slot j := if j = i then x.1 else x.2.val.slot j
    rep := D.congr x.2.val.rep (by
      filter_upwards [eventually_cofinite_ne i] with j hj
      exact (ite_eq_right hj).symm)
    allowed j := by
      split
      · subst j
        exact h
      exact x.2.val.allowed j }
  refine ⟨y,Prod.ext (ite_eq_left rfl) (Subtype.ext ?_)⟩
  apply Entry.ext
  intro j
  by_cases he : j = i
  · subst j
    exact (D.mask_in {i} y (Finset.mem_singleton_self _)).trans x.2.property.symm
  exact (D.mask_out {i} y (mt Finset.mem_singleton.mp he)).trans (ite_eq_right he)

lemma split_labels {z : D.model.A} (h : z ∈ D.model.block n) :
    (D.split i).linear z ∈ span (slots E (D.others i).model) n
      (fun x => (periodic (D.seam i)).fits x.1) := by
  apply map_of_span _ h
  rintro _ ⟨x,rfl⟩
  rw [Map.linear_gen]
  exact span_gen (M:=slots E (D.others i).model)
    (P:=fun x => (periodic (D.seam i)).fits x.1) (x.allowed i)

end Full
end HaefligerThurston.FiniteSlot
