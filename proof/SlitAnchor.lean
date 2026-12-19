import SlitPhysical

/-!
# A single common compact model for the finite-list complex

Any resolved compact subgroup contained in all stages gives the
same homology in the tested degree by the actual inclusion.
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Slit
open Rapid Set Filter Real AffinePlot Placement.Linear Refinement Tail

variable {I E P H V W : Type} [AddCommGroup V] [AddCommGroup W]
  {Y : Assembly.Complex V} {Z : Assembly.Complex W}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {a : Weight I} {n p : ℕ}

namespace System

variable (F : System H Z) (f : ∀ s, Assembly.ChainMap Y (F.stage s).C)

def initial : Assembly.ChainMap Y F.union.C :=
  (into (F.include_stage ∅)).comp (f ∅)

theorem initial_bijective (h : ∀ s, Function.Bijective ((f s).map n))
    (same : ∀ s, (f s).f = (f ∅).f) : Function.Bijective ((F.initial f).map n) := by
  constructor
  · apply ((F.initial f).map_injective_iff n).mpr
    rintro z hz ⟨v,⟨s,hv⟩,he⟩
    apply ((f s).map_injective_iff n).mp (h s).1 _ hz
    exact ⟨v,hv,he.trans (congrArg (fun q : V →+ W => q z) (same s).symm)⟩
  apply ((F.initial f).map_surjective_iff n).mpr
  rintro z ⟨⟨s,hs⟩,hd⟩
  obtain ⟨x,hx,v,hv,he⟩ := ((f s).map_surjective_iff n).mp (h s).2 z ⟨hs,hd⟩
  rw [same s] at he
  exact ⟨x,hx,v,⟨s,hv⟩,he⟩

end System

namespace Shape

def medium (U : Shape I E) (a : Weight I) : Medium a E :=
  TestMap.compactMedium (region_compatible (U.solid a))

end Shape

namespace Uniform

variable (B : H → Coordinates I E (ℝ × P)) (U : Shape I E) (j : H) (X : Medium a E)
    (e : U.mark a ≤ X.val) (W : Shape I E)
    (hw : ∀ s, W.mark a ≤ ((list B U j).stage s).mark a)

def via (e : U.mark a ≤ X.val) (W : Shape I E)
    (hw : ∀ s, W.mark a ≤ ((list B U j).stage s).mark a) (s : Finset H) :
    Assembly.ChainMap (W.medium a).model.complex ((relative B U j X).stage s).C :=
  let R := (list B U j).stage s
  (R.smooth X ((stage_le B U j a s).trans e)).comp
    (Medium.inclusion (X:=W.medium a) (Y:=R.medium a) (hw s)).chain

omit [FiniteDimensional ℝ P] in
lemma via_value (s : Finset H) :
    (via B U j X e W hw s).f = (via B U j X e W hw ∅).f := by
  apply AddMonoidHom.ext
  intro z
  let R := (list B U j).stage s
  let T := (list B U j).stage ∅
  exact (Medium.include_comp (X:=W.medium a) (Y:=R.medium a) (Z:=X) (hw s)
    ((stage_le B U j a s).trans e) z).trans
    (Medium.include_comp (X:=W.medium a) (Y:=T.medium a) (Z:=X) (hw ∅)
      ((stage_le B U j a ∅).trans e) z).symm

lemma via_bijective (h : Family.Low I P (p+1))
    (g : Resolution ((Shape.ball I E).mark a) (W.mark a) (p+1)) (s : Finset H) :
    Function.Bijective ((via B U j X e W hw s).map (p+1)) := by
  let R := (list B U j).stage s
  have hl := (stage_resolved B U j a (Nat.succ_pos _) h s).self
  have q := Medium.inclusion_bijective (X:=W.medium a) (Y:=R.medium a) (hw s)
    (g.map_larger hl (hw s))
  have hd := (stage_le B U j a s).trans e
  have r := TestMap.inclusion_bijective (X:=X) (region_compatible (R.solid a)) hd
    (restrict_comparison hd (R.cuttable a).cutoff (Nat.succ_pos _) hl.lower le_rfl)
  let A := R.smooth X hd
  let J := (Medium.inclusion (X:=W.medium a) (Y:=R.medium a) (hw s)).chain
  have he : ⇑((via B U j X e W hw s).map (p+1)) =
      ⇑(A.map (p+1)) ∘ ⇑(J.map (p+1)) := funext (fun _ => Assembly.ChainMap.comp_map _ _ _ _)
  rw [he]
  exact r.comp q

theorem via_union (h : Family.Low I P (p+1))
    (g : Resolution ((Shape.ball I E).mark a) (W.mark a) (p+1)) :
    Function.Bijective (((relative B U j X).initial (via B U j X e W hw)).map (p+1)) :=
  System.initial_bijective _ _ (via_bijective _ _ _ _ _ _ _ h g) (via_value _ _ _ _ _ _ _)

omit [FiniteDimensional ℝ P] in
lemma first_le (a : Weight I) (s : Finset H) :
    (Family.pieces B U j).mark a ≤ ((list B U j).stage s).mark a := by
  apply Region.Subset.le
  intro w R hr i z hz
  refine ⟨hz.1,?_⟩
  rw [ListOfShapes.covers]
  exact Or.inl hz.2

def anchor (e : U.mark a ≤ X.val) :=
  (relative B U j X).initial (via B U j X e (Family.pieces B U j) (first_le B U j a))

theorem single_bijective (h : Family.Low I P (p+1)) :
    Function.Bijective ((anchor B U j X e).map (p+1)) := by
  have : Nonempty H := ⟨j⟩
  exact via_union _ _ _ _ _ _ _ h (Family.resolved B U (Nat.succ_pos _) h a j).self

theorem single_two : Function.Bijective ((anchor B U j X e).map 2) :=
  single_bijective _ _ _ _ _ (fun b => ThinArray.below_two b _ _)

end Uniform
end HaefligerThurston.ThinArray.Slit
