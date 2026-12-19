import SlitSystems

/-!
# Subcomplexes defined by a single simultaneous support region
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Slit
open AffinePlot Placement.Linear Refinement Tail TestMap

variable {I J E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {a : Weight I} {X Y Z : Medium a E} {n : ℕ}

lemma Medium.include_injective (e : X.val ≤ Y.val) :
    Function.Injective (Medium.inclusion e).linear := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  apply descend_zero (Medium.inclusion e) (AddMonoidHom.id _) _ hz
  intro k x y h
  have he : x = y := by
    apply Observations.Label.ext
    intro t
    apply Subgroup.inclusion_injective e
    exact congrArg (fun v : Y.Plot k => v.val t) h
  rw [he]

lemma Medium.include_comp (e : X.val ≤ Y.val) (h : Y.val ≤ Z.val) (z : X.model.A) :
    (Medium.inclusion h).linear ((Medium.inclusion e).linear z) =
      (Medium.inclusion (X:=X) (Y:=Z) (e.trans h)).linear z := by
  apply Model.on_gen (f:=(Medium.inclusion h).linear.comp (Medium.inclusion e).linear)
  intro k x
  rw [AddMonoidHom.comp_apply,Model.Map.linear_gen,Model.Map.linear_gen,Model.Map.linear_gen]
  rfl

lemma kernel_le {A B : Subgroup (ambient a E)} [A.Normal] [B.Normal] (X : Medium a E)
    (e : A ≤ B) :
    (X.observations.project (QuotientGroup.mk' (A.subgroupOf X.val))).linear.ker ≤
      (X.observations.project (QuotientGroup.mk' (B.subgroupOf X.val))).linear.ker := by
  intro z hz
  apply descend_zero _ _ _ (AddMonoidHom.mem_ker.mp hz)
  intro k x y h
  rw [Model.Map.linear_gen,Model.Map.linear_gen]
  apply congrArg Model.gen
  apply Medium.project_eq.mpr
  intro t
  have he := Medium.project_eq.mp h t
  rw [QuotientGroup.mk'_apply,QuotientGroup.mk'_apply,QuotientGroup.eq] at he ⊢
  exact Subgroup.subgroupOf_mono X.val e he

namespace Shape

variable (U V : Shape I E) (X : Medium a E)

def kernel := TestMap.relative (compact X (region_compatible (U.solid a)))

def selected (S : J → I → Set E) := TestMap.relative (TestMap.sheet X (region_compatible (U.solid a))
  (fun j => region_compatible (exterior a (S j))))

def smooth (e : U.mark a ≤ X.val) :=
  smoothInclusion (X:=X) (region_compatible (U.solid a)) e

def supported (e : U.mark a ≤ X.val) : Assembly.Domain X.model.complex :=
  imageDomain ((U.kernel X).incl.comp (U.smooth X e))

lemma support_gen (e : U.mark a ≤ X.val) {z : X.model.A} :
    z ∈ (U.supported X e).fit n ↔ ∃ v ∈ (compactMedium
      (region_compatible (U.solid a))).model.grade n, (inside (X:=X)
        (region_compatible (U.solid a)) e).linear v = z := Iff.rfl

lemma support_mono (h : U.mark a ≤ V.mark a) (e : U.mark a ≤ X.val) (d : V.mark a ≤ X.val) :
    Included (U.supported X e) (V.supported X d) := by
  intro k z hz
  obtain ⟨v,hv,rfl⟩ := (U.support_gen X e).mp hz
  let S := compactMedium (region_compatible (U.solid a))
  let T := compactMedium (region_compatible (V.solid a))
  let F := Medium.inclusion (X:=S) (Y:=T) h
  exact (V.support_gen X d).mpr ⟨F.linear v,F.grade hv,
    Medium.include_comp (X:=S) (Y:=T) (Z:=X) h d v⟩

lemma kernel_mono (h : U.mark a ≤ V.mark a) : Included (U.kernel X) (V.kernel X) := by
  intro k z hz
  exact ⟨hz.1,AddSubgroup.mem_iInf.mpr fun _ =>
    kernel_le X h (AddSubgroup.mem_iInf.mp hz.2 ())⟩

lemma selected_mono (S : J → I → Set E) (h : U.mark a ≤ V.mark a) :
    Included (U.selected X S) (V.selected X S) := by
  intro k z hz
  refine ⟨hz.1,AddSubgroup.mem_iInf.mpr ?_⟩
  rintro (_|j)
  · exact kernel_le X h (AddSubgroup.mem_iInf.mp hz.2 none)
  exact AddSubgroup.mem_iInf.mp hz.2 (some j)

lemma support_included (e : U.mark a ≤ X.val) : Included (U.supported X e) (U.kernel X) :=
  image_included (U.smooth X e)

lemma support_iso (e : U.mark a ≤ X.val)
    (h : Function.Bijective (Discrete.inclusion ((U.mark a).subgroupOf X.val) (n+1))) :
    Function.Bijective ((into (U.support_included X e)).map (n+1)) :=
  image_bijective (U.smooth X e)
    (Medium.include_injective (X:=compactMedium (region_compatible (U.solid a))) (Y:=X) e)
    (TestMap.inclusion_bijective _ _ h)

end Shape
end HaefligerThurston.ThinArray.Slit
