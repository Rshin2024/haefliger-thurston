import FullSlotMask

/-!
# The kernel of the germ map is detected by a finite clearing
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot
open Placement.Linear (Model)
open Placement.Linear.Model Refinement Set Filter FreeAbelianGroup
open ThinArray.Slit (pairs pairs_iff)

variable {M : Model} {A : Action M} {I E B J W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n : ℕ}

lemma outside_finset {P : I → Prop} (h : ∀ᶠ i in cofinite, P i) :
    ∃ s : Finset I, ∀ i ∉ s, P i := by
  classical
  have e := eventually_cofinite.mp h
  exact ⟨e.toFinset,fun i hi => by_contra (fun he => hi (e.mem_toFinset.mpr he))⟩

namespace Full

variable (D : Full I E B J A)

lemma equal_finite {T : Set (D.Entry n)} (h : T.Finite) :
    ∃ s : Finset I, ∀ x ∈ T, ∀ y ∈ T, x.germ = y.germ →
      (D.clear s).f x = (D.clear s).f y := by
  have e : ∀ᶠ i in cofinite, ∀ x ∈ T, ∀ y ∈ T, x.germ = y.germ → x.slot i = y.slot i := by
    apply (eventually_all_finite h).mpr
    intro x _
    apply (eventually_all_finite h).mpr
    intro y _
    by_cases he : x.germ = y.germ
    · exact ((D.equal x.rep y.rep).mp he).mono (fun _ u _ => u)
    exact Eventually.of_forall (fun _ u => (he u).elim)
  obtain ⟨s,hs⟩ := outside_finset e
  refine ⟨s,?_⟩
  intro x hx y hy eq
  apply Entry.ext
  intro i
  change (D.masked s x).slot i = (D.masked s y).slot i
  by_cases hm : i ∈ s
  · rw [D.mask_in _ _ hm,D.mask_in _ _ hm]
  rw [D.mask_out _ _ hm,D.mask_out _ _ hm]
  exact hs i hm x hx y hy eq

theorem kernel [Finite W] {z : Col W D.model} (h : ∀ w, z w ∈ D.model.grade n)
    (e : D.project.linear.comp z = 0) : ∃ s : Finset I, (D.clear s).linear.comp z = 0 := by
  obtain ⟨T,hT,hz⟩ := finite_columns (M:=D.model) (z:=z)
    (fun w => D.model.grade_le _ (h w))
  obtain ⟨s,hs⟩ := D.equal_finite hT
  let R := fun x y : D.Entry n => x.germ = y.germ
  refine ⟨s,AddMonoidHom.ext ?_⟩
  intro w
  have hp : z w ∈ pairs D.model n R := (pairs_iff D.project (fun _ _ => Iff.rfl)).mpr
    ⟨h w,DFunLike.congr_fun e w⟩
  have he : Equivalence R := ⟨fun _ => rfl,Eq.symm,Eq.trans⟩
  apply eq_of_span (f:=(D.clear s).linear) (g:=0) _ (restrict_pairs he (hz w) hp)
  rintro _ ⟨x,y,⟨hx,hy,hg⟩,rfl⟩
  rw [map_sub,Map.linear_gen,Map.linear_gen,hs x hx y hy hg,sub_self,AddMonoidHom.zero_apply]

lemma project_comp_clear (s : Finset I) (z : Col W D.model) :
    D.project.linear.comp ((D.clear s).linear.comp z) = D.project.linear.comp z :=
  AddMonoidHom.ext (fun w => D.project_clear _ (z w))

lemma clear_comp_union [DecidableEq I] (s t : Finset I) (z : Col W D.model) :
    (D.clear s).linear.comp ((D.clear t).linear.comp z) = (D.clear (s ∪ t)).linear.comp z :=
  AddMonoidHom.ext (fun w => D.clear_union _ _ (z w))

lemma clear_comp_d (s : Finset I) (z : Col W D.model) :
    D.model.d.comp ((D.clear s).linear.comp z) = (D.clear s).linear.comp (D.model.d.comp z) :=
  AddMonoidHom.ext (fun w => (D.clear s).commute (z w))

lemma project_d (z : Col W D.model) :
    M.d.comp (D.project.linear.comp z) = D.project.linear.comp (D.model.d.comp z) :=
  AddMonoidHom.ext (fun w => D.project.commute (z w))

end Full
end HaefligerThurston.FiniteSlot
