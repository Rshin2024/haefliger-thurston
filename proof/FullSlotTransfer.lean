import FullSlotSplit

/-!
# The literal one-slot kernel agrees with the diagonal chain model
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot.Full
open Placement.Linear (Model)
open Placement.Linear.Model Refinement Set Filter FreeAbelianGroup
open ThinArray.Slit (pairs_iff)

variable {M : Model} {A : Action M} {I E B J W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (D : Full I E B J A) (i : I) {n : ℕ} {H : J → AddSubgroup (FreeAbelianGroup W)}

def testCompact := (mark (D.room i).total).product (D.rest i).compact

def testSheet (j : J) := (see (D.sheet j i)).product ((D.rest i).sheet j)

lemma compact_split (x y : D.Entry n) :
    D.tests.compact.same x y ↔
      (D.testCompact i).same ((D.split i).f x) ((D.split i).f y) := by
  constructor
  · exact fun h => ⟨h.2 i,(D.omit_keeps i).compact h⟩
  intro e
  refine ⟨e.2.1,?_⟩
  intro j
  by_cases he : j = i
  · subst j;exact e.1
  have hj : j ∉ ({i} : Finset I) := mt Finset.mem_singleton.mp he
  rw [← D.mask_out {i} x hj,← D.mask_out {i} y hj]
  exact e.2.2 j

lemma sheet_split (j : J) (x y : D.Entry n) :
    (D.tests.sheet j).same x y ↔
      (D.testSheet i j).same ((D.split i).f x) ((D.split i).f y) := by
  constructor
  · exact fun h => ⟨h.2 i,(D.omit_keeps i).sheet j h⟩
  intro e
  refine ⟨e.2.1,?_⟩
  intro k
  by_cases he : k = i
  · subst k;exact e.1
  have hk : k ∉ ({i} : Finset I) := mt Finset.mem_singleton.mp he
  rw [← D.mask_out {i} x hk,← D.mask_out {i} y hk]
  exact e.2.2 k

lemma drop_iff {z : (slots E (D.others i).model).A} :
    z ∈ (System.drop (D.others i).action E).ker n ↔
    z ∈ (slots E (D.others i).model).grade n ∧
      (factor (FiniteSlot.model E) (D.others i).model).second.linear z = 0 :=
  pairs_iff _ (fun _ _ => ⟨fun h => h.2,fun h => ⟨True.intro,h⟩⟩)

lemma split_omit (z : D.model.A) :
    (factor (FiniteSlot.model E) (D.others i).model).second.linear ((D.split i).linear z) =
    (D.omitAt i).linear z := by
  apply on_gen (f:=(factor (FiniteSlot.model E) (D.others i).model).second.linear.comp
    (D.split i).linear)
  intro k x
  rw [AddMonoidHom.comp_apply,Map.linear_gen,Map.linear_gen,Map.linear_gen]
  rfl

lemma split_fit {z : Col W D.model} (hz : z ∈ D.tests.fit H n)
    (he : (D.clear {i}).linear.comp z = 0) :
    (D.split i).linear.comp z ∈ ((D.oneSlot i).full H (D.room i).total).fit n := by
  obtain ⟨a,b⟩ := (D.tests.mem H).mp hz
  refine ((D.oneSlot i).mem H).mpr ⟨fun w =>
    Test.maps (F:=D.split i) (S:=D.testCompact i) (fun _ _ => (D.compact_split i _ _).mp) (a w),
    fun j w hw => Test.maps (F:=D.split i) (S:=D.testSheet i j)
      (fun _ _ => (D.sheet_split i j _ _).mp) (b j w hw),?_,
    fun w => D.split_labels i (D.tests.compact.ker_block (a w))⟩
  intro w
  apply (D.drop_iff i).mpr
  exact ⟨(D.split i).grade (D.tests.compact.ker_grade (a w)),
    (D.split_omit i _).trans (DFunLike.congr_fun (D.omit_zero i he) w)⟩

lemma unsplit {v : Col W (slots E (D.others i).model)}
    (hv : v ∈ ((D.oneSlot i).full H (D.room i).total).fit n) :
    ∃ z ∈ D.tests.fit H n, (D.clear {i}).linear.comp z = 0 ∧ (D.split i).linear.comp z = v := by
  obtain ⟨a,b,c,p⟩ := ((D.oneSlot i).mem H).mp hv
  obtain ⟨z,hz,rfl⟩ := lift_columns_on_span (D.split i)
    (fun w => ((D.drop_iff i).mp (c w)).1) p (D.split_image i)
  refine ⟨z,(D.tests.mem H).mpr ⟨?_,?_⟩,?_,rfl⟩
  · exact fun w => Test.reflection _ (D.testCompact i) (D.split i)
      (fun _ _ _ => (D.compact_split i _ _).mpr) (hz w) (a w)
  · exact fun j w hw => Test.reflection _ (D.testSheet i j) (D.split i)
      (fun _ _ _ => (D.sheet_split i j _ _).mpr) (hz w) (b j w hw)
  apply AddMonoidHom.ext
  intro w
  change (D.clear {i}).linear (z w) = 0
  rw [← D.restore_omit i,← D.split_omit i]
  exact (congrArg (D.others i).inclusion.linear ((D.drop_iff i).mp (c w)).2).trans (map_zero _)

end HaefligerThurston.FiniteSlot.Full
