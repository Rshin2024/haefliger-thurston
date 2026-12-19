import SlitUniform

/-!
# Finite stages with one support list for the entire family

The distinguished member is included at each stage, avoiding any
special convention for the empty list of additional strips.
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Slit
open Rapid Set Filter Real

variable {I E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {a : Weight I} {p : ℕ}

structure ListOfShapes (I E J : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  part : J → Shape I E
  first : J

namespace ListOfShapes

variable (F : ListOfShapes I E J) {s t : Finset J}

def Covers (s : Finset J) (U : Shape I E) :=
  ∀ i u R, U.data.allows i u R =
    {x | x ∈ (F.part F.first).data.allows i u R ∨
      ∃ j ∈ s, x ∈ (F.part j).data.allows i u R}

def Good (s : Finset J) (U : Shape I E) := F.Covers s U ∧
  ∀ (a : Weight I) (p : ℕ), 0 < p → (∀ j, (F.part j).Resolved a p) → U.Resolved a p

lemma finite_shape (s : Finset J) : ∃ U, F.Good s U := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨F.part F.first,?_,fun _ _ _ h => h _⟩
    intro i u R
    ext x
    simp
  | @insert j s _ ih =>
    obtain ⟨U,hU,he⟩ := ih
    refine ⟨U.join (F.part j),?_,fun a p hp h => (he a p hp h).join (h j) hp⟩
    intro i u R
    change U.data.allows i u R ∪ (F.part j).data.allows i u R = _
    rw [hU]
    ext x
    simp only [Set.mem_union,Set.mem_ofPred_eq,Finset.mem_insert]
    constructor
    · rintro ((h|⟨k,hk,h⟩)|h)
      · exact Or.inl h
      · exact Or.inr ⟨k,Or.inr hk,h⟩
      exact Or.inr ⟨j,Or.inl rfl,h⟩
    rintro (h|⟨k,hk,h⟩)
    · exact Or.inl (Or.inl h)
    rcases hk with rfl|hk
    · exact Or.inr h
    exact Or.inl (Or.inr ⟨k,hk,h⟩)

def stage (s : Finset J) := (F.finite_shape s).choose

lemma covers (s : Finset J) : F.Covers s (F.stage s) :=
  (F.finite_shape s).choose_spec.1

lemma resolved (s : Finset J) (hp : 0 < p) (h : ∀ j, (F.part j).Resolved a p) :
    (F.stage s).Resolved a p := (F.finite_shape s).choose_spec.2 a p hp h

lemma stage_to (a : Weight I) (s : Finset J) {U : Shape I E}
    (he : ∀ j i w R, 0 ≤ R → (F.part j).data.allows i w R ⊆ U.data.allows i w R) :
    (F.stage s).mark a ≤ U.mark a := by
  apply Region.Subset.le
  intro w R hr i x hx
  refine ⟨hx.1,?_⟩
  have h := hx.2
  rw [F.covers] at h
  rcases h with h|⟨j,_,h⟩
  · exact he _ _ _ _ hr h
  exact he j _ _ _ hr h

lemma monotone (a : Weight I) (he : s ⊆ t) :
    (F.stage s).mark a ≤ (F.stage t).mark a := by
  apply Region.Subset.le
  intro w R hr i x hx
  refine ⟨hx.1,?_⟩
  have h := hx.2
  rw [F.covers] at h ⊢
  rcases h with h|⟨j,hj,h⟩
  · exact Or.inl h
  exact Or.inr ⟨j,he hj,h⟩

lemma member (a : Weight I) {j : J} (hj : j ∈ s) :
    (F.part j).mark a ≤ (F.stage s).mark a := by
  apply Region.Subset.le
  intro w R hr i x hx
  refine ⟨hx.1,?_⟩
  rw [F.covers]
  exact Or.inr ⟨j,hj,hx.2⟩

end ListOfShapes
end HaefligerThurston.ThinArray.Slit
