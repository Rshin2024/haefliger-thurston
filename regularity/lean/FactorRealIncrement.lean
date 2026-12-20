import FactorRealBudget

/-!
# A single error in the low word

Combining the exact inverse argument with the finite affine Taylor
estimate costs O(δ²) times the high input budget. No constant is allowed
to depend on the moving input or on the scale.
-/

noncomputable section
namespace HaefligerThurston.Factor.Concrete
open MeasureTheory Set Metric Coordinates Geometry Geometry.Data Word
open scoped ContDiff commutatorElement

lemma increment_arithmetic {δ η D Q α β γ V : ℝ} (hd : Range δ)
    (he' : η ≤ δ^16) (hE : η ≤ D*Q) (hD : 0 ≤ D) (hQ : 0 ≤ Q)
    (ha : 0 ≤ α) (hb : 0 ≤ β) (hc : 0 ≤ γ) (hv : 0 ≤ V) :
    β*time δ * (V*freq δ ^ 2*Q) +
    α*η * (γ*(time δ + Q/time δ)) + α*η * (β*time δ) ≤
      (β*V + α*γ*(D+1) + α*β*D) * δ^2 * Q := by
  have ht := hd.tpos
  have ht' : time δ ≤ δ^2 := pow_le_pow_of_le_one hd.pos.le hd.one (by decide)
  have h₁ : β*time δ * (V*freq δ ^ 2*Q) ≤ β*V*δ^2*Q := by
    have h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hd.gain (mul_nonneg hb hv)) hQ
    linarith only [h]
  have h₂ : η * (time δ + Q/time δ) ≤ (D+1)*δ^2*Q := by
    rw [mul_add,show η*(Q/time δ) = (η/time δ)*Q by ring]
    linarith only [mul_le_mul hE ht' ht.le (mul_nonneg hD hQ),
      mul_le_mul_of_nonneg_right ((hd.low_div he').trans ht') hQ]
  have h₃ : η*time δ ≤ D*δ^2*Q := by
    linarith only [mul_le_mul hE ht' ht.le (mul_nonneg hD hQ)]
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ (mul_nonneg ha hc),
    mul_le_mul_of_nonneg_left h₃ (mul_nonneg ha hb)]

variable {I : Type} [Fintype I] [DecidableEq I] {μ : Measure (Space I)} [μ.IsAddHaarMeasure]
  {s m : ℕ} {F : Frame I m} {δ : ℝ} {h : Jet I} {z : Plan μ F s}

omit [DecidableEq I] in
lemma Motion.bracket_compact (P : Motion I) {f : Space I → Space I} (hs : InnerSupport f) :
    HasCompactSupport (P.bracket f) := by
  have h := hs.two.compact
  have hdir : HasCompactSupport (P.direction f) := by
    apply HasCompactSupport.intro ((h.fderiv ℝ).isCompact)
    intro x hx
    have he : fderiv ℝ f x = 0 := by
      by_contra hn
      exact hx (subset_tsupport _ hn)
    rw [direction,he,zero_apply]
  exact (h.comp_left (g:=fun y => P.d • y) (by simp)).sub hdir

namespace Frame

def increment (F : Frame I m) (δ : ℝ) (p : Space I → Space I) (l : Fin m)
    (tail : List (Fin m)) :=
  let U := (F.right δ p l * F.left δ l)⁻¹ * word (tail.map (F.cell δ p))
  (F.motion l).finite (time δ) (F.second l p) ∘ asHomeo U -
    (F.motion l).bracket (F.second l p)

omit [DecidableEq I] in
lemma increment_smooth (F : Frame I m) (δ : ℝ) {f : Space I → Space I}
    (hf : ContDiff ℝ ∞ f) (l : Fin m) (tail : List (Fin m)) :
    ContDiff ℝ ∞ (F.increment δ f l tail) := by
  let U := (F.right δ f l * F.left δ l)⁻¹ * word (tail.map (F.cell δ f))
  have hs : ContDiff ℝ ∞ (⇑(asHomeo U)) := Rapid.smooth U.val
  exact (((F.motion l).finite_smooth (F.second_smooth _ hf) _).comp hs).sub
    ((F.motion l).bracket_smooth (F.second_smooth _ hf))

omit [DecidableEq I] in
lemma increment_compact (F : Frame I m) {f : Space I → Space I}
    (hd : Range δ) (hf : InnerSupport f) (l : Fin m) (tail : List (Fin m)) :
    HasCompactSupport (F.increment δ f l tail) := by
  let U := (F.right δ f l * F.left δ l)⁻¹ * word (tail.map (F.cell δ f))
  have hs := F.second_support l hf
  have hk := ((F.motion l).finite_support hs hd.tpos.le
    (hd.tiny.trans (by norm_num : (1:ℝ)/64 ≤ 1/8))).compact
  exact (hk.comp_homeomorph (asHomeo U)).sub ((F.motion l).bracket_compact hs)

end Frame

namespace Plan

variable [Nonempty I] (z : Plan μ F s)

set_option maxHeartbeats 500000 in
theorem increment_order (i r : ℕ) (hr : core I ≤ r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {δ : ℝ}, z.Small δ → ∀ (p : Smoothing μ (freq δ) z.C)
      (h : Jet I), h ∈ onBall μ s (δ^16) → ∀ Q, OrderBounds z p h i r Q →
      ∀ l (tail : List (Fin m)), tail.length ≤ m →
        orderNorm μ r (F.increment δ (p.p h) l tail) ≤ C*δ^2*Q := by
  have hr' : 3 < r := by unfold core bottom at hr; omega
  obtain ⟨C,hC,hc⟩ := difference_asymmetric μ hr'
  let α := z.finiteCost
  let β := z.smallCost
  let γ := z.c.price r m * z.D i
  let V := Motion.fullCost I (r+1) * z.D i
  let U := β*V + α*γ*(z.D i+1) + α*β*z.D i
  have ha : 0 ≤ α := z.finiteCost_nn
  have hb : 0 < β := z.smallCost_pos
  have hD := zero_le_one.trans (z.hD i)
  have hg : 0 ≤ γ := mul_nonneg (zero_le_one.trans (z.c.price_one _ _)) hD
  have hv : 0 ≤ V := mul_nonneg (Motion.fullCost_nn _) hD
  have hu : 0 ≤ U := by unfold U; positivity
  have hc' := zero_le_one.trans hC
  have he := Motion.errorCost_nn (I:=I) r
  refine ⟨C*U + Motion.errorCost I r*z.D i,by positivity,?_⟩
  intro δ H p h hh Q o l tail hlen
  let P := F.motion l
  let f := F.second l (p.p h)
  let D := P.finite (time δ) f
  let T := (F.right δ (p.p h) l * F.left δ l)⁻¹ * word (tail.map (F.cell δ (p.p h)))
  have hq := o.nn
  have ht := H.tpos
  have ht' := H.tiny.trans (by norm_num : (1:ℝ)/64 ≤ 1/8)
  have hf : ContDiff ℝ ∞ f := F.second_smooth _ (p.smooth h)
  have hs : InnerSupport f := F.second_support l (p.inner_support H.toRange h)
  have hd : ContDiff ℝ ∞ D := P.finite_smooth hf _
  have hk : WithinTwo D := P.finite_support hs ht.le ht'
  have hhigh : total μ (r+1) D ≤ V*freq δ^2*Q := by
    apply (P.finite_total μ hf hs ht ht' (r+1)).trans
    apply (mul_le_mul_of_nonneg_left (o.extra l) (Motion.fullCost_nn _)).trans
    exact le_of_eq (by unfold V; ring)
  obtain ⟨htight,hmap,hlow,hm⟩ := H.argument_bounds p hh o l tail hlen
  have hmove : orderNorm μ r (D ∘ asHomeo T - D) ≤ C*U*δ^2*Q := by
    apply (hc hmap htight hd hk (mul_pos hb ht) H.products (H.finite_low p h l) hlow).trans
    rw [mul_assoc C,mul_assoc C]
    apply mul_le_mul_of_nonneg_left _ hc'
    have hn := apply_nonneg (q μ s 0) h
    apply (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hhigh (mul_pos hb ht).le)
      (mul_le_mul_of_nonneg_left hm (mul_nonneg ha hn))) le_rfl).trans
    exact increment_arithmetic H.toRange hh o.initial hD hq ha hb.le hg hv
  have hfinite : orderNorm μ r (D - P.bracket f) ≤ Motion.errorCost I r*z.D i*δ^2*Q := by
    apply (P.finite_error μ hf hs ht ht' r).trans
    apply (mul_le_mul_of_nonneg_left (o.extra l) (mul_nonneg he ht.le)).trans
    linarith only [mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left H.gain (mul_nonneg he hD)) hq]
  have eq : F.increment δ (p.p h) l tail = (D ∘ asHomeo T - D) + (D - P.bracket f) := by
    exact (sub_add_sub_cancel _ _ _).symm
  rw [eq]
  apply (order_add μ (hd.sub (P.bracket_smooth hf)) ((hd.comp hmap.forward).sub hd)
    (hk.compact.sub (P.bracket_compact hs))
    ((hk.compact.comp_homeomorph _).sub hk.compact) r).trans
  exact (add_le_add hmove hfinite).trans_eq (by ring)

end Plan
end HaefligerThurston.Factor.Concrete
