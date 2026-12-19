import SlitCompact

/-!
# Vertical comparison on jointly smooth tails of arbitrary strips

The compact inclusion is the actual inclusion on the labeled plots.
For any nonempty family of sheet tests the simultaneous kernel has
zero homology through the specified degree.
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Slit
open Rapid Filter Set Real AffinePlot Placement.Linear Refinement Tail

variable {I E P J K : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a : Weight I} {n p : ℕ}

lemma Medium.inclusion_bijective [CompleteSpace E] {X Y : Medium a E} (e : X.val ≤ Y.val)
    (h : Function.Bijective (Bar.rmap (Subgroup.inclusion e) (n+1))) :
    Function.Bijective ((Medium.inclusion e).chain.map (n+1)) := by
  have eq : ⇑((Medium.inclusion e).chain.map (n+1)) =
      ⇑(Y.comparison n).symm ∘ (Bar.rmap (Subgroup.inclusion e) (n+1)) ∘ X.comparison n := by
    funext z
    apply (Y.comparison n).injective
    rw [Function.comp_apply,AddEquiv.apply_symm_apply]
    obtain ⟨v,rfl⟩ := X.model.complex.cls_surj _ z
    exact congrArg (Bar.cls _ _) (Subtype.ext (Medium.read_inclusion e v.val))
  rw [eq]
  exact (Y.comparison n).symm.bijective.comp (h.comp (X.comparison n).bijective)

namespace Family

variable [FiniteDimensional ℝ E] [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [Nonempty J] (B : J → Coordinates I E (ℝ × P)) (U : Shape I E) (X : Medium a E)

theorem compatible (a : Weight I) : Compatible (mark B U a) := by
  intro n x y t h
  exact compatible_shapes (by decide : 0 < 1) (resolved B U (by decide : 0 < 1)
    (fun _ _ h₀ h₁ => False.elim (by omega)) a) x y t h

def source (a : Weight I) : Medium a E := TestMap.compactMedium (compatible B U a)

def piece (a : Weight I) (j : J) : Medium a E :=
  TestMap.compactMedium (region_compatible ((pieces B U j).solid a))

def join (a : Weight I) (j : J) : Model.Map (piece B U a j).model (source B U a).model :=
  Medium.inclusion (X:=piece B U a j) (Y:=source B U a) (Shape.mark_le (pieces B U) j a)

def compactModel := (TestMap.relative (TestMap.compact X (compatible B U a))).C

def inclusion (e : U.mark a ≤ X.val) :
    Assembly.ChainMap (source B U a).model.complex (compactModel B U X) :=
  TestMap.smoothInclusion (compatible B U a) ((mark_le B U a).trans e)

def intersection (S : K → I → Set E) :=
  (TestMap.relative (TestMap.sheet X (compatible B U a)
    (fun k => region_compatible (exterior a (S k))))).C

theorem smooth_single (h : Low I P (p+1)) (a : Weight I) (j : J) :
    Function.Bijective ((join B U a j).chain.map (p+1)) :=
  Medium.inclusion_bijective (X:=piece B U a j) (Y:=source B U a) _
    (single B U (Nat.succ_pos _) h a j)

theorem smooth_inclusion (e : U.mark a ≤ X.val) (hp : 0 < p) (h : Low I P p) (hn : n+1 ≤ p) :
    Function.Bijective ((inclusion B U X e).map (n+1)) :=
  TestMap.inclusion_bijective _ _ (restricted B U e hp h hn)

theorem smooth_lower (e : U.mark a ≤ X.val) (hp : 0 < p) (h : Low I P p) (hn : n < p) :
    Subsingleton ((compactModel B U X).H n) := by
  apply TestMap.compact_vanishes
  exact Discrete.compact_vanishes _ hp ((Bar.vanishes_iff _ _).mp
    (subgroup_vanishing ((mark_le B U a).trans e) (lower B U hp h a))) hn

theorem smooth_selected (e : U.mark a ≤ X.val) {S : K → I → Set E}
    (hs : Selected (U.solid a) S) (j : K) (hp : 0 < p) (h : Low I P p) (hn : n ≤ p) :
    Subsingleton ((intersection B U X S).H n) :=
  TestMap.selected_vanishes X _ _ (selected B U e hs j hp h hn)

theorem smooth_inclusion_two (e : U.mark a ≤ X.val) :
    Function.Bijective ((inclusion B U X e).map 2) :=
  smooth_inclusion B U X e (by decide : 0 < 2) (fun b => ThinArray.below_two b _ _) le_rfl

theorem smooth_selected_two (e : U.mark a ≤ X.val) {S : K → I → Set E}
    (hs : Selected (U.solid a) S) (j : K) (hn : n ≤ 2) :
    Subsingleton ((intersection B U X S).H n) :=
  smooth_selected B U X e hs j (by decide : 0 < 2) (fun b => ThinArray.below_two b _ _) hn

end Family
end HaefligerThurston.ThinArray.Slit
