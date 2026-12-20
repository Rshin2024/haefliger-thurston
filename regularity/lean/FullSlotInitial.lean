import FullSlotEnlargement

/-!
# The compact subcomplex given by the first cofinite strip
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot.Layers
open Placement.Linear (Model)
open Placement.Linear.Model Refinement FreeAbelianGroup Assembly
open ThinArray ThinArray.Slit
open Fourier.Slot.Rect (action compact)

variable {I E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {a : Weight I} (T : Slit.Layers a E H) (X : Medium a E) {p n : ℕ}

def initial : Test (action X) where
  same := Physical (T.patch ∅).area
  equiv _ := by
    constructor
    · exact fun x => ((T.patch ∅).physical_pair x x).mpr rfl
    · exact fun h => ((T.patch ∅).physical_pair _ _).mpr
        (((T.patch ∅).physical_pair _ _).mp h).symm
    exact fun h k => ((T.patch ∅).physical_pair _ _).mpr
      ((((T.patch ∅).physical_pair _ _).mp h).trans (((T.patch ∅).physical_pair _ _).mp k))
  sample h v := ((T.patch ∅).physical_pair _ _).mpr
    (Fourier.Slot.Rect.sample (((T.patch ∅).physical_pair _ _).mp h) v)

lemma initial_subtest : Full.Subtest (initial T X) (compact T X) := fun _ h => ⟨∅,h⟩

lemma initial_source (e : T.Within X) :
    (initial T X).source = (T.patch ∅).supported X (e ∅) := by
  apply domain_equal
  intro k z
  rw [Test.source_span,Patch.supported_eq]
  rfl

lemma first_eq (e : T.Within X) :
    (T.first X e).f =
      (TestMap.inside (X:=X) (region_compatible (T.patch ∅).area) (e ∅)).linear := by
  apply AddMonoidHom.ext
  intro z
  exact Medium.include_comp (X:=T.base) (Y:=T.base) (Z:=X)
    (T.mono (Finset.empty_subset ∅)).le (e ∅) z

lemma first_image (e : T.Within X) :
    imageDomain ((T.relative X).union.incl.comp (T.first X e)) =
      (T.patch ∅).supported X (e ∅) := by
  apply domain_equal
  intro k z
  rw [Patch.support_gen]
  change (∃ v ∈ T.base.model.grade k, (T.first X e).f v = z) ↔ _
  rw [first_eq]
  rfl

theorem initial_comparison (e : T.Within X)
    (h : ∀ n, 0 < n → n ≤ p → T.Resolves n) :
    Computes (initial T X).source (compact T X).target p := by
  rw [initial_source T X e,target_eq,← first_image]
  refine ⟨image_included _,?_⟩
  rintro (_|i) hi
  · exact ⟨fun _ _ _ => (domain_zero _).elim _ _,fun _ => ⟨0,(domain_zero _).elim _ _⟩⟩
  apply image_bijective (T.first X e) _ (T.first_bijective X e (h _ (Nat.succ_pos _) hi))
  rw [first_eq]
  exact Medium.include_injective (X:=T.base) (Y:=X) (e ∅)

theorem initial_to_union (e : T.Within X) (hp : 0 < p)
    (h : ∀ n, 0 < n → n ≤ p → T.Resolves n) :
    Computes (initial T X).source (compact T X).source p := by
  let R := (initial T X).source
  let S := (compact T X).source
  let Y := (compact T X).target
  have a := initial_comparison T X e h
  have b := computes T X e (h _ hp le_rfl) hp
  let f : Included R S := Test.mono (initial_subtest T X)
  refine ⟨f,?_⟩
  intro k hk
  have he : Function.Bijective (⇑((into b.inside).map k) ∘ ⇑((into f).map k)) :=
    (Computes.included_comp f b.inside k) ▸ a.compare k hk
  refine ⟨fun _ _ e => he.1 (congrArg ((into b.inside).map k) e),?_⟩
  intro y
  obtain ⟨x,ex⟩ := he.2 ((into b.inside).map _ y)
  exact ⟨x,(b.compare k hk).1 ex⟩

end HaefligerThurston.FiniteSlot.Layers
