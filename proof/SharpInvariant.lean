import SharpDefect

/-! The character calculation on a support subspace at the endpoint. -/
namespace HaefligerThurston.Sharp
open HaefligerThurston.WeightedCE
variable {ι A M : Type} [Fintype ι] [DecidableEq ι] [CommRing A] [Algebra ℚ A]
  [AddCommGroup M] [Module ℚ M] {C : Chart ι A} {S T : Submodule ℚ (ι → A)}
  {D : Pairing ι A M}
local notation "⟪" X ", " Y "⟫" => vfBracket C X Y

def SupportedInv (C : Chart ι A) (S : Submodule ℚ (ι → A)) (D : Pairing ι A M) :=
  ∀ P, ∀ X ∈ S, ∀ Y ∈ S, D (vfBracket C P X) Y = -D X (vfBracket C P Y)

lemma Twisted.restrict (h : Twisted C S D) (s : Supported C S) (t : Supported C T)
    (i : T ≤ S) (j : T ≤ derived C S) : SupportedInv C T D := by
  intro P X hx Y hy
  rw [h P _ (i hx) _ (i hy), h.symmetric s (j (t.mixed P _ hy)) (j hx)]

namespace SupportedInv
variable (h : SupportedInv C T D) (t : Supported C T)
include h t

lemma twice (P Q : ι → A) {X Y : ι → A} (hx : X ∈ T) (hy : Y ∈ T) :
    D ⟪P,⟪Q,X⟫⟫ Y = D X ⟪Q,⟪P,Y⟫⟫ := by
  rw [h _ _ (t.mixed Q _ hx) _ hy, h Q _ hx _ (t.mixed P _ hy),neg_neg]

lemma casimir (i : ι) {X Y : ι → A} (hx : X ∈ T) (hy : Y ∈ T) :
    D (cas C i X) Y = D X (cas C i Y) := by
  unfold cas
  simp only [map_add,map_sub,LinearMap.add_apply,LinearMap.sub_apply]
  rw [h.twice t _ _ hx hy,h.twice t _ _ hx hy,h.twice t _ _ hx hy]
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
    have e := h (shear C i l) _ (t.axes X hx l i) _ (t.axes Y hy i i)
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
end SupportedInv

def Skew (B : ℕ → ℕ → Pairing ι A M) :=
  ∀ a b X Y, B a b X Y = -B b a Y X

variable {q : ℕ} {B : ℕ → ℕ → Pairing ι A M}

theorem endpoint_twist (law : RestrictedLaw C S B q) (alt : Skew B)
    (m a : ℕ) (ha : 2*q ≤ a) : Twisted C S (shiftDefect B m a q) := by
  intro P X hx Y hy
  have e := law (a-q) (q+m) q (by omega) (by omega) le_rfl P X Y hx hy
  have f := law (a-q) q (q+m) (by omega) le_rfl (by omega) P X Y hx hy
  rw [show a-q+(q+m)=a+m from by omega,show a-q+q=a from by omega,
      show q+m+q=q+(q+m) from by omega, alt (q+m) a] at e
  rw [show a-q+(q+m)=a+m from by omega,show a-q+q=a from by omega,
      alt q (a+m)] at f
  have t := e.trans f.symm
  simp only [shiftDefect,LinearMap.sub_apply]
  rw [← sub_eq_iff_eq_add.mpr t, sub_neg_eq_add]
  abel

theorem endpoint [Nontrivial ι] (law : RestrictedLaw C S B q) (alt : Skew B)
    (s : Supported C S) (t : Supported C T) (i : T ≤ S) (j : T ≤ derived C S)
    (m a : ℕ) (ha : 2*q ≤ a) {X Y : ι → A} (hx : X ∈ T) (hy : Y ∈ T) :
    B (a+m) q X Y = B a (q+m) X Y := by
  apply sub_eq_zero.mp
  exact ((endpoint_twist law alt m a ha).restrict s t i j).zero t hx hy
end HaefligerThurston.Sharp
