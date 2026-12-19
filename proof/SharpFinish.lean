import SharpNormalize

/-! Finish the supported calculation in degree two. -/
namespace HaefligerThurston.Sharp
open HaefligerThurston.WeightedCE
variable {ι A M : Type} [Fintype ι] [DecidableEq ι] [CommRing A] [Algebra ℚ A]
  [AddCommGroup M] [Module ℚ M] {C : Chart ι A} {S T : Submodule ℚ (ι → A)}
  {D : Pairing ι A M}
local notation "⟪" X ", " Y "⟫" => vfBracket C X Y


inductive Probe (C : Chart ι A) : (ι → A) → Prop where
  | tran (i : ι) : Probe C (tr i)
  | dil (i : ι) : Probe C (dilation C i)
  | quadratic (i : ι) : Probe C (quad C i)
  | lin (i j : ι) : Probe C (shear C i j)

def TestInv (C : Chart ι A) (S : Submodule ℚ (ι → A)) (D : Pairing ι A M) :=
  ∀ P, Probe C P → ∀ X ∈ S, ∀ Y ∈ S, D (vfBracket C P X) Y = -D X (vfBracket C P Y)

namespace TestInv
variable (h : TestInv C T D) (t : Supported C T)
include h t

lemma twice {P Q : ι → A} (p : Probe C P) (q : Probe C Q) {X Y : ι → A} (hx : X ∈ T) (hy : Y ∈ T) :
    D ⟪P,⟪Q,X⟫⟫ Y = D X ⟪Q,⟪P,Y⟫⟫ := by
  rw [h _ p _ (t.mixed Q _ hx) _ hy, h Q q _ hx _ (t.mixed P _ hy),neg_neg]

lemma casimir (i : ι) {X Y : ι → A} (hx : X ∈ T) (hy : Y ∈ T) :
    D (cas C i X) Y = D X (cas C i Y) := by
  unfold cas
  simp only [map_add,map_sub,LinearMap.add_apply,LinearMap.sub_apply]
  rw [h.twice t (.dil i) (.dil i) hx hy,h.twice t (.tran i) (.quadratic i) hx hy,
    h.twice t (.quadratic i) (.tran i) hx hy]
  abel

lemma cross {i j : ι} (he : i ≠ j) {f g : A} (hx : axis i f ∈ T) (hy : axis j g ∈ T) :
    D (axis i f) (axis j g) = 0 := by
  have e := h.casimir t i hx hy
  rw [cas_same, cas_cross C i j he, map_nsmul,LinearMap.smul_apply,map_zero] at e
  have u : (↑(4:ℕ) : ℚ) • D (axis i f) (axis j g) = 0 := by
    rw [Nat.cast_smul_eq_nsmul]; exact e
  exact (smul_eq_zero.mp u).resolve_left (by norm_num)

theorem zero [Nontrivial ι] {X Y : ι → A} (hx : X ∈ T) (hy : Y ∈ T) : D X Y = 0 := by
  rw [←axis_sum X,map_sum,LinearMap.sum_apply,←axis_sum Y]
  apply Finset.sum_eq_zero
  intro i _
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro j _
  by_cases he : i=j
  · subst j
    obtain ⟨l,hl⟩ := exists_ne i
    have e := h (shear C i l) (.lin i l) _ (t.axes X hx l i) _ (t.axes Y hy i i)
    have f := t.mixed (shear C i l) _ (t.axes X hx l i)
    have g := t.mixed (shear C i l) _ (t.axes Y hy i i)
    rw [(shear_acts C i l (Ne.symm hl) (X i)).1] at f e
    rw [(shear_acts C i l (Ne.symm hl) (Y i)).2] at g e
    have hf := T.add_mem f (t.axes X hx i i)
    rw [sub_add_cancel] at hf
    rw [map_sub,LinearMap.sub_apply,h.cross t hl hf (t.axes Y hy i i),
        h.cross t hl (t.axes X hx l i) g,zero_sub,neg_zero,neg_eq_zero] at e
    exact e
  · exact h.cross t he (t.axes X hx i i) (t.axes Y hy j j)
end TestInv


theorem supported_exact [Nontrivial ι] (s : Region C S)
    (law : InnerLaw C S D) {X Y : ι → A} (hx : X ∈ S) (hy : Y ∈ S) :
    D X Y = normalize C D ⟪X,Y⟫ := by
  let R := D - coboundary C (normalize C D)
  have hr : InnerLaw C S R := subtract_coboundary C D law _
  have ht : ∀ i X, X ∈ S → R (tr i) X = 0 := normalized_tr C s D law
  have he : ∀ X, X ∈ S → R C.coord X = 0 := normalized_euler C s D law
  have tests : TestInv C S R := by
    intro P hp U hu V hv
    have hkill : ∀ Z ∈ S, R P Z = 0 := by
      cases hp with
      | tran i => exact ht i
      | dil i => exact kills_linear C s R hr ht he i i
      | lin i j => exact kills_linear C s R hr ht he i j
      | quadratic i => exact kills_quad C s R hr ht he i
    exact eq_neg_of_add_eq_zero_left ((hr P U V hv).trans (hkill _ (s.mixed U V hv)))
  exact sub_eq_zero.mp (tests.zero s.toSupported hx hy)

theorem sharp_factorization [Nontrivial ι]
    {U V : Submodule ℚ (ι → A)} {q : ℕ} {B : ℕ → ℕ → Pairing ι A M}
    (law : Laws C S B q) (sm : Collar C T V) (c : Collar C V U) (big : Collar C U S)
    (m : ℕ) (hm : 4*q ≤ m) :
    ∃ L : (ι → A) →ₗ[ℚ] M, ∀ (a b : ℕ), q ≤ a → q ≤ b → a+b=m →
      ∀ X ∈ T, ∀ Y ∈ T, B a b X Y = L ⟪X,Y⟫ := by
  let H := c.testPair (B (m-q) q)
  have hl : InnerLaw C T H := c.inner_law sm (law.mid big hm)
  refine ⟨normalize C H, ?_⟩
  intro a b ha hb hs X hx Y hy
  have e := supported_exact sm.inner hl hx hy
  rw [law.common big hm ha hb hs (c.sub (sm.sub hx)) (c.sub (sm.sub hy)),←e]
  unfold H
  rw [c.testPair_apply,c.id _ (sm.sub hx),c.id _ (sm.sub hy)]

end HaefligerThurston.Sharp
