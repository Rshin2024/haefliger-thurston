import FactorRealChange

/-!
# The actual corrected output Y ∘ Φ − id

The leading coefficient on Φ is 1+δ² and does not depend on derivative
order. Both the correction and the sharp estimate on Φ use the same
fixed finite budget on the residual g.
-/

noncomputable section
namespace HaefligerThurston.Factor
open MeasureTheory Set Metric Coordinates Geometry
open scoped ContDiff

namespace Coordinates

variable {I : Type*} [Fintype I] [DecidableEq I]
  (μ : Measure (Space I)) [μ.IsAddHaarMeasure]
  {g u : Space I → Space I} {T : Space I ≃ₜ Space I} {r : ℕ} {M W : ℝ}

/-- Unit support for a displacement. -/
def WithinOne (g : Space I → Space I) : Prop := ∀ x, 1 < ‖x‖ → g x = 0

omit [DecidableEq I] in
lemma WithinOne.support (hg : WithinOne g) : ∀ x ∉ closedBall (0:Space I) 1, g x = 0 :=
  fun x hx => hg x (by simpa [mem_closedBall_zero_iff] using hx)

omit [DecidableEq I] in
lemma WithinOne.two (hg : WithinOne g) : WithinTwo g :=
  fun x hx => hg x (by linarith)

open Geometry.Data in
theorem tame_product (hW : 1 ≤ W) (hw : LowSource μ W) (hm : 1 ≤ M) (hr : 2*bottom I < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {g u : Space I → Space I} {T : Space I ≃ₜ Space I} {L : ℝ},
      Change M T u → ContDiff ℝ ∞ g → WithinTwo g →
      W * total μ (2*bottom I) g ≤ 1 → W * total μ (2*bottom I) u ≤ 1 →
      (∀ z, ‖fderiv ℝ g z‖ ≤ L) →
      orderNorm μ r (u + g ∘ T) ≤
        (1+L) * orderNorm μ r u + C * (total μ r g + total μ (r-1) u) := by
  obtain ⟨C,hC,h⟩ := tame_compose μ hW hw hm hr
  refine ⟨C,hC,?_⟩
  intro g u T L ht hg hs h₁ h₂ hl
  apply (order_add μ (hg.comp ht.forward) ht.smooth
    (hs.compact.comp_homeomorph T) ht.inside.compact r).trans
  rw [add_mul,one_mul,add_assoc]
  exact add_le_add le_rfl (h ht hg hs h₁ h₂ hl)

end Coordinates

namespace Geometry.Data

variable {I : Type*} [Fintype I] [DecidableEq I]
  (μ : Measure (Space I)) [μ.IsAddHaarMeasure]
  {a : Atlas (Space I)} {δ η ε : ℝ} {g y : Space I → Space I}
  (b : Data a δ η ε g)

def corrected (y : Space I → Space I) := b.output + y ∘ (b.Φ a.m)

omit [DecidableEq I] in
lemma corrected_value (y : Space I → Space I) (x : Space I) :
    x + b.corrected y x = b.Φ a.m x + y (b.Φ a.m x) := by
  simp only [corrected,output,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq]
  abel

omit [DecidableEq I] in
lemma corrected_smooth (hy : ContDiff ℝ ∞ y) : ContDiff ℝ ∞ (b.corrected y) :=
  b.output_smooth.add (hy.comp (b.product_smooth _).1)

omit [DecidableEq I] in
lemma corrected_support (hy : WithinOne y) : WithinOne (b.corrected y) := by
  intro x hx
  apply add_left_cancel (a:=x)
  rw [b.corrected_value,b.product_support _ x (by linarith [b.δpos]),hy x hx]

omit [DecidableEq I] in
lemma final_change : Change ((2:ℝ)^(2*a.m)) (b.Φ a.m) b.output := by
  have h := b.product_lip a.m le_rfl
  have hp : (1+2*ε)^(2*a.m) ≤ (2:ℝ)^(2*a.m) :=
    pow_le_pow_left₀ (by have := b.εpos; positivity) (by linarith [b.εsmall]) _
  refine ⟨?_,b.output_smooth,(b.product_smooth _).2,?_,(h.1.mono hp).deriv,(h.2.mono hp).deriv⟩
  · intro x
    change _ = x + (b.Φ a.m x - x)
    abel
  · intro x hx
    apply b.output_vanishes
    rw [mem_closedBall_zero_iff]
    linarith

variable [Nonempty I]

/-- This is the pair of estimates needed for Bounds.fragment and
Bounds.compose. The lower quantity common to both is total μ (r-1) g. -/
theorem real_iteration (a : Atlas (Space I)) :
    ∃ W C : ℝ, 1 ≤ W ∧ 1 ≤ C ∧ ∀ r : ℕ, 2*bottom I + 1 < r → ∃ K : ℝ, 1 ≤ K ∧
      ∀ {δ η ε : ℝ} {g y : Space I → Space I} (b : Data a δ η ε g),
        W * total μ (2*bottom I+1) g ≤ δ^2 → ε ≤ δ^2 →
        ContDiff ℝ ∞ y → WithinOne y → W * total μ (2*bottom I) y ≤ δ^2 →
        orderNorm μ r b.output ≤
          expansion (Module.finrank ℝ (Space I)) r C δ * orderNorm μ r g +
          K * total μ (r-1) g ∧
        orderNorm μ r (b.corrected y) ≤
          (1+C*δ^2) * orderNorm μ r b.output + K * (orderNorm μ r y + total μ (r-1) g) := by
  obtain ⟨B,C,hB,hC,h⟩ := real_expansion μ a
  obtain ⟨P,hP,hp⟩ := low_source μ
  obtain ⟨D,hD,hd⟩ := h (2*bottom I+1) (by omega)
  let W := max P (max B (P*D))
  have hpW : P ≤ W := le_max_left _ _
  have hbW : B ≤ W := (le_max_left _ _).trans (le_max_right _ _)
  have hdW : P*D ≤ W := (le_max_right _ _).trans (le_max_right _ _)
  have hP' := zero_le_one.trans hP
  refine ⟨W,max 1 C,hP.trans hpW,le_max_left _ _,?_⟩
  intro r hr
  obtain ⟨R,hR,hf⟩ := h r (by omega)
  obtain ⟨S,hS,hl⟩ := h (r-1) (by omega)
  obtain ⟨V,hV,hv⟩ := total_to_order μ (isCompact_closedBall (0:Space I) 1) subset_rfl r
  obtain ⟨U,hU,hu⟩ := tame_product μ hP hp
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=2*a.m)) (by omega : 2*bottom I < r)
  let K := max 1 (max R (U * max V S))
  have hRK : R ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hUK : U * max V S ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨K,le_max_left _ _,?_⟩
  intro δ η ε g y b hg he hy hs hy'
  have hδ := b.δpos
  have hδ' : δ^2 ≤ 1 := by nlinarith [b.δsmall]
  have hB' : B * total μ (2*bottom I) g ≤ 1 := (mul_le_mul hbW
    (total_mono μ (Nat.le_succ _) g) (total_nn ..) (hP'.trans hpW)).trans (hg.trans hδ')
  have h₁ : P * total μ (2*bottom I) y ≤ δ^2 :=
    (mul_le_mul_of_nonneg_right hpW (total_nn ..)).trans hy'
  have h₂ : P * total μ (2*bottom I) b.output ≤ 1 := by
    apply (mul_le_mul_of_nonneg_left
      ((total_mono μ (Nat.le_succ _) b.output).trans (hd b hB' he).2) hP').trans
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hdW (total_nn ..)).trans (hg.trans hδ')
  constructor
  · exact (hf b hB' he).1.trans (add_le_add
      (mul_le_mul_of_nonneg_right (expansion_mono hC (le_max_right _ _) hδ.le) (order_nn ..))
      (mul_le_mul_of_nonneg_right hRK (total_nn ..)))
  · have hdy (x : Space I) : ‖fderiv ℝ y x‖ ≤ max 1 C * δ^2 :=
      ((hp.deriv hy hs.two x).trans h₁).trans
        (le_mul_of_one_le_left (sq_nonneg _) (le_max_left _ _))
    apply (hu b.final_change hy hs.two (h₁.trans hδ') h₂ hdy).trans
    apply add_le_add le_rfl
    apply le_trans _ (mul_le_mul_of_nonneg_right hUK (add_nonneg (order_nn ..) (total_nn ..)))
    rw [mul_assoc,mul_add (max V S)]
    exact mul_le_mul_of_nonneg_left (add_le_add
      ((hv y hy hs.support).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (order_nn ..)))
      ((hl b hB' he).2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (total_nn ..)))) hU

end Geometry.Data
end HaefligerThurston.Factor
