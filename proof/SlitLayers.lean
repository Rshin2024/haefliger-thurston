import SlitTranslate

/-!
# A family of support patches indexed by finite permitted direction lists

The stage for the empty list contains the distinguished strip. The
same comparison can be translated to any center and added over
disjoint components, retaining the shared list of directions.
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Slit
open Rapid Set Filter Real Tail Tail.Bar

variable {I E J P K : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] {a : Weight I} {p : ℕ}

structure Layers (a : Weight I) (E J : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  patch : Finset J → Patch a E
  mono : ∀ {s t}, s ⊆ t → (patch s).Smaller (patch t)

namespace Layers

variable (D F : Layers a E J)

def Resolves (D : Layers a E J) (p : ℕ) : Prop :=
  ∀ s, Resolution (D.patch ∅).mark (D.patch s).mark p

def Within [CompleteSpace E] (X : Medium a E) : Prop :=
  ∀ s, (D.patch s).mark ≤ X.val

def Inside (S : K → I → Set E) : Prop := ∀ s, Selected (D.patch s).area S

def shift (c : I → E) : Layers a E J where
  patch s := (D.patch s).shift c
  mono e := (D.mono e).shift c

def join : Layers a E J where
  patch s := (D.patch s).union (F.patch s)
  mono e := (D.mono e).union (F.mono e)

def Separate : Prop := ∀ s, Disjoint (D.patch s).mark (F.patch s).mark

variable {D F}

lemma Resolves.shift (h : D.Resolves p) (c : I → E) : (D.shift c).Resolves p :=
  fun s => Translation.resolve c (U:=D.patch ∅) (V:=D.patch s) (h s)

lemma separate_of_zone (h : ∀ (s : Finset J) (w : Witness a) (R : ℝ), 0 ≤ R → ∀ᶠ i in cofinite,
    Disjoint ((D.patch s).area.zone w R i) ((F.patch s).area.zone w R i)) :
    D.Separate F :=
  fun s => Region.mark_disjoint (h s)

variable [FiniteDimensional ℝ E]

theorem Resolves.join (h : D.Resolves p) (k : F.Resolves p) (e : D.Separate F) (hp : 0 < p) :
    (D.join F).Resolves p := by
  intro s
  change Resolution ((D.patch ∅).union (F.patch ∅)).mark
    ((D.patch s).union (F.patch s)).mark _
  rw [Patch.union_mark,Patch.union_mark]
  exact DisjointComponents.transfer (h s) (k s) (e s) (h ∅).lower hp
    (D.patch ∅).localize.cutoff (D.patch s).localize.cutoff

variable [FiniteDimensional ℝ P]

def strips (a : Weight I) (B : J → Coordinates I E (ℝ × P)) (U : Shape I E) (j : J) :
    Layers a E J where
  patch s := Patch.fromShape a ((Uniform.list B U j).stage s)
  mono := by
    intro s t e w R hr i x hx
    refine ⟨hx.1,?_⟩
    have h := hx.2
    rw [ListOfShapes.covers] at h ⊢
    rcases h with h|⟨l,hl,h⟩
    · exact Or.inl h
    exact Or.inr ⟨l,e hl,h⟩

theorem strips_resolve (a : Weight I) (B : J → Coordinates I E (ℝ × P)) (U : Shape I E)
    (j : J) (hp : 0 < p) (h : Family.Low I P p) : (strips a B U j).Resolves p := by
  intro s
  have k := (Uniform.stage_resolved B U j a hp h s).self
  have m := (Uniform.stage_resolved B U j a hp h ∅).self
  have e := (Uniform.list B U j).monotone a (Finset.empty_subset s)
  exact ⟨e,k.lower,m.map_larger k e⟩

end Layers
end HaefligerThurston.ThinArray.Slit
