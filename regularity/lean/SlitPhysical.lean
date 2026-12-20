import SlitPairs

/-!
# Physical generators for compact and marked chains on the smooth tail
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Slit
open Rapid Filter Real Set AffinePlot Placement.Linear Refinement TestMap

variable {I E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {a : Weight I} {X : Medium a E} {n : ℕ}

namespace Shape

variable (U : Shape I E)

lemma lift_label (e : U.mark a ≤ X.val) (x : X.Plot n) :
    Physical (U.solid a) x (X.model.base n) ↔
      ∃ y, (inside (X:=X) (region_compatible (U.solid a)) e).f y = x := by
  rw [physical_iff]
  constructor
  · intro he
    have hv (t : Choice I n) : (x.val t).val ∈ U.mark a := by
      have h := Medium.project_eq.mp he t
      change QuotientGroup.mk' ((U.mark a).subgroupOf X.val) (x.val t) =
        QuotientGroup.mk' ((U.mark a).subgroupOf X.val) 1 at h
      rw [map_one,QuotientGroup.mk'_apply,QuotientGroup.eq_one_iff] at h
      exact h
    let y : (compactMedium (region_compatible (U.solid a))).Plot n :=
      ⟨fun t => ⟨(x.val t).val,hv t⟩,x.good,Subtype.ext (congrArg (fun z : X.val => z.val) x.based)⟩
    exact ⟨y,Observations.Label.ext fun _ => Subtype.ext rfl⟩
  rintro ⟨y,rfl⟩
  exact (inside_image _ e y).trans (Model.Map.based _ _).symm

def generators (X : Medium a E) (n : ℕ) :=
  AddSubgroup.closure {z | ∃ x : X.Plot n, Physical (U.solid a) x (X.model.base n) ∧
    z = Model.red (M:=X.model) x}

lemma supported_eq (e : U.mark a ≤ X.val) (n : ℕ) :
    (U.supported X e).fit n = U.generators X n := by
  apply le_antisymm
  · intro z hz
    obtain ⟨v,hv,rfl⟩ := (U.support_gen X e).mp hz
    apply map_of_span _ hv
    rintro _ ⟨y,rfl⟩
    rw [Model.Map.linear_red]
    exact AddSubgroup.subset_closure ⟨_,(U.lift_label e _).mpr ⟨y,rfl⟩,rfl⟩
  apply (AddSubgroup.closure_le _).mpr
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨y,rfl⟩ := (U.lift_label e x).mp hx
  exact (U.support_gen X e).mpr ⟨_,Model.red_mem _,Model.Map.linear_red _ y⟩

end Shape

end HaefligerThurston.ThinArray.Slit

namespace HaefligerThurston.ThinArray.Slit.Uniform
open Placement.Linear

variable {I E P H K : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] {a : Weight I} {n : ℕ}
  (B : H → Coordinates I E (ℝ × P)) (U : Shape I E) (j : H) (X : Medium a E)

theorem source_iff (e : U.mark a ≤ X.val) {z : X.model.A} :
    z ∈ (source B U j X e).union.fit n ↔ ∃ s, z ∈ ((list B U j).stage s).generators X n := by
  rw [System.union_mem]
  exact exists_congr (fun _ => by rw [← Shape.supported_eq _ ((stage_le B U j a _).trans e)];rfl)

theorem relative_iff {z : X.model.A} :
    z ∈ (relative B U j X).union.fit n ↔
      ∃ s, z ∈ pairs X.model n (Physical (((list B U j).stage s).solid a)) := by
  rw [System.union_mem]
  exact exists_congr (fun _ => shape_pairs _)

theorem selected_iff (S : K → I → Set E) {z : X.model.A} :
    z ∈ (selected B U j X S).union.fit n ↔ z ∈ (relative B U j X).union.fit n ∧
      ∀ k, z ∈ pairs X.model n (Physical (exterior a (S k))) := by
  rw [System.union_mem,relative_iff,← exists_and_right]
  exact exists_congr (fun _ => sheet_pairs _ _)

end HaefligerThurston.ThinArray.Slit.Uniform
