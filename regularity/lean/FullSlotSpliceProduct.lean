import FullSlotProjection

/-!
# The mixed-product formula on the compact simultaneous complex
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot
open Placement.Linear (Model Binary)
open Placement.Linear.Model Refinement Set Assembly

variable {M : Model} {A : Action M} {I E B J : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {D : Full I E B J A}
  {n p : ℕ}

lemma Test.active_lower (T : Test A) (h : Basis.AcyclicBelow T.source.C p) :
    Basis.AcyclicBelow T.active.model.complex p := by
  intro i hi hp
  apply (T.active.model.complex.vanishes i).mpr
  intro z hz
  have g : T.active.inclusion.linear z ∈ T.source.C.cycles i :=
    ⟨T.source_image.mpr ⟨z,hz.1,rfl⟩,(T.active.inclusion.chain.onCycles _ hz).2⟩
  obtain ⟨v,hv,e⟩ := (T.source.C.vanishes i).mp (h _ hi hp) g
  obtain ⟨u,hu,rfl⟩ := T.source_image.mp hv
  exact ⟨u,hu,T.active_inj ((T.active.inclusion.commute u).symm.trans e)⟩

namespace Splicing.Respects

variable {U : Splicing D} {T : Test D.action} (h : U.Respects T)

def binary (S : Set I) : Binary T.active.model T.active.model T.active.model where
  mix := {
    pair x y := ⟨_,h.active S x.property y.property⟩
    based _ := Subtype.ext (U.diagonal _ _)
    natural _ _ _ := Subtype.ext (U.pull _ _ _ _) }
  first := Placement.Linear.identity _
  second := Placement.Linear.identity _
  reconstruct _ := Subtype.ext (U.diagonal _ _)

lemma left (S : Set I) (z : T.active.model.A) :
    T.active.inclusion.linear ((h.binary S).left.linear z) =
    (U.mask S).linear (T.active.inclusion.linear z) := by
  apply on_gen (f:=T.active.inclusion.linear.comp (h.binary S).left.linear)
    (g:=(U.mask S).linear.comp T.active.inclusion.linear)
  intro k x
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,Map.linear_gen,Map.linear_gen,
    Map.linear_gen,Map.linear_gen]
  rfl

lemma right (S : Set I) (z : T.active.model.A) :
    T.active.inclusion.linear ((h.binary S).right.linear z) =
    (U.mask Sᶜ).linear (T.active.inclusion.linear z) := by
  apply on_gen (f:=T.active.inclusion.linear.comp (h.binary S).right.linear)
    (g:=(U.mask Sᶜ).linear.comp T.active.inclusion.linear)
  intro k x
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,Map.linear_gen,Map.linear_gen,
    Map.linear_gen,Map.linear_gen]
  apply congrArg (gen (M:=D.model))
  apply Full.Entry.ext
  intro i
  change (U.mix S (D.model.base k) x.val).slot i = ((U.mask Sᶜ).f x.val).slot i
  by_cases hi : i ∈ S
  · rw [U.left hi,U.outside (show i ∉ Sᶜ from fun h => h hi)];rfl
  rw [U.right hi,U.inside (show i ∈ Sᶜ from hi)]

include h in
theorem split_cycle (low : Basis.AcyclicBelow T.source.C (n+1))
    (S : Set I) {z : D.model.A} (hz : z ∈ T.source.C.cycles (n+1)) :
    z - (U.mask S).linear z - (U.mask Sᶜ).linear z ∈ T.source.C.bounds (n+1) := by
  obtain ⟨v,hv,rfl⟩ := T.source_image.mp hz.1
  have hd : T.active.model.d v = 0 := by
    apply T.active_inj
    rw [← Map.commute,map_zero]
    exact hz.2
  let F := h.binary S
  have e := F.formula (T.active_lower low) hv
  rw [hd,map_zero,add_zero] at e
  refine ⟨_,T.source_image.mpr ⟨_,F.fill_grade (T.active.model.grade_le _ hv),rfl⟩,?_⟩
  change D.model.d (T.active.inclusion.linear (F.fill v)) = _
  rw [Map.commute,e,map_sub,map_sub,h.left,h.right]

theorem detect (low : Basis.AcyclicBelow T.source.C (n+1)) :
    (T.source.masks U.masks h.source).Detect (n+1) := by
  intro S z e g
  obtain ⟨v,rfl⟩ := T.source.C.cls_surj _ z
  rw [ChainMap.map_cls,T.source.C.cls_zero] at e g
  apply (T.source.C.cls_zero _ _).mpr
  change (U.mask S).linear v.val ∈ T.source.C.bounds (n+1) at e
  change (U.mask Sᶜ).linear v.val ∈ T.source.C.bounds (n+1) at g
  have f := h.split_cycle low S v.property
  have l := AddSubgroup.add_mem _ (AddSubgroup.add_mem _ f g) e
  simpa only [sub_add_cancel] using! l

end Splicing.Respects
end HaefligerThurston.FiniteSlot
