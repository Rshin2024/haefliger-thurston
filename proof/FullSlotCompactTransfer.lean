import FullSlotCompactAxis

/-!
# The one-slot split on actual compact plots
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot
open Placement.Linear (Model)
open Placement.Linear.Model Refinement Set Filter FreeAbelianGroup Assembly

variable {M N : Model} {A : Action M} {C : Action N} {I E B J W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

lemma Test.columns_lift {T : Test A} {R : Test C} (F : Map M N)
    (e : ∀ y : N.obj n, R.active.fits y → ∃ x, T.active.fits x ∧ F.f x = y)
    {z : Col W N} (hz : z ∈ (tensor W R.source).fit n) :
    ∃ x ∈ (tensor W T.source).fit n, F.linear.comp x = z := by
  have h : R.source.fit n ≤ (T.source.fit n).map F.linear := by
    rw [R.source_span]
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨x,hx,rfl⟩ := e y hy
    exact ⟨red x,T.source_red hx,F.linear_red x⟩
  choose v hv e using fun i : W => AddSubgroup.mem_map.mp (h (hz (of i)))
  refine ⟨lift v,fun w => on_columns (z:=lift v) (D:=T.source.fit n)
    (fun i => by rw [lift_apply_of];exact hv i) w,?_⟩
  apply FreeAbelianGroup.lift_ext
  intro i
  rw [AddMonoidHom.comp_apply,lift_apply_of]
  exact e i

namespace Full

variable {D : Full I E B J A} (i : I)

lemma split_active (x : D.Entry n) :
    D.tests.compact.active.fits x ↔ (D.testCompact i).active.fits ((D.split i).f x) := by
  have e := D.compact_split i x (D.model.base n)
  rw [(D.split i).based] at e
  exact e

lemma active_image (x : (slots E (D.others i).model).obj n) (hx : (D.testCompact i).active.fits x) :
    ∃ y, D.tests.compact.active.fits y ∧ (D.split i).f y = x := by
  have e := (Test.product_active (D.room i).total (D.rest i).compact x).mp hx
  let F := Exterior.seams _ (D.seam i) (D.apart i)
  have p : (periodic (D.seam i)).fits x.1 :=
    F.transfer ((Look.equiv _).symm e.1.exterior) (F.base n)
  obtain ⟨y,rfl⟩ := D.split_image i x p
  exact ⟨y,(split_active i y).mpr hx,rfl⟩

lemma split_source {z : Col W D.model} (hz : z ∈ (tensor W D.tests.compact.source).fit n) :
    (D.split i).linear.comp z ∈ (tensor W (D.testCompact i).source).fit n :=
  fun w => Test.map_source _ _ (D.split i) (fun x => (split_active i x).mp) (hz w)

lemma unsplit_source {v : Col W (slots E (D.others i).model)}
    (hv : v ∈ (tensor W (D.testCompact i).source).fit n) :
    ∃ z ∈ (tensor W D.tests.compact.source).fit n, (D.split i).linear.comp z = v :=
  Test.columns_lift _ (active_image i) hv

lemma unsplit_source_bounds {z : Col W D.model}
    (h : (D.split i).linear.comp z ∈ (tensor W (D.testCompact i).source).C.bounds n) :
    z ∈ (tensor W D.tests.compact.source).C.bounds n := by
  obtain ⟨v,hv,e⟩ := h
  obtain ⟨y,hy,rfl⟩ := unsplit_source i hv
  refine ⟨y,hy,push_injective W (D.split_inj i) ?_⟩
  have g := (push W (D.split i)).commute _ _ ((tensor W D.tests.compact.source).small _ hy)
  exact g.symm.trans e

lemma active_single {v : Col W (slots E (D.others i).model)}
    (hv : v ∈ (tensor W (D.testCompact i).source).fit n)
    (he : ∀ w, (factor (FiniteSlot.model E) (D.others i).model).second.linear (v w) = 0) :
    v ∈ (D.single W i).fit n := by
  have d (w) : v w ∈ (System.drop (D.others i).action E).ker n :=
    (D.drop_iff i).mpr ⟨(hv w).1,he w⟩
  refine ((D.oneSlot i).mem _).mpr ⟨fun w => (D.testCompact i).included _ (hv w),
    ?_,d,?_⟩
  · intro j w hw
    rw [AddSubgroup.mem_bot.mp hw,map_zero]
    exact AddSubgroup.zero_mem _
  intro w
  apply span_mono _ (hv w).2
  intro x hx
  obtain ⟨y,_,rfl⟩ := active_image i x hx
  exact y.allowed i

end Full
end HaefligerThurston.FiniteSlot
