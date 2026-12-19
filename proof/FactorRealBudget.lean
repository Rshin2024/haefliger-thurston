import FactorRealWordEval

/-!
# Budgets for one low-word increment

The same argument covers the order just below, at, or just above a
given input order. The last case pays one extra inverse scale.
-/

noncomputable section
namespace HaefligerThurston.Factor.Concrete
open MeasureTheory Set Metric Coordinates Geometry Geometry.Data Word
open scoped ContDiff

variable {I : Type} [Fintype I] [DecidableEq I]
  {μ : Measure (Space I)} [μ.IsAddHaarMeasure]
  {s m : ℕ} {F : Frame I m} {δ : ℝ} {h : Jet I} {z : Plan μ F s}

/-- One high order r with scalar budget Q derived from input index i. -/
structure OrderBounds (z : Plan μ F s) (p : Smoothing μ (freq δ) z.C)
    (h : Jet I) (i r : ℕ) (Q : ℝ) : Prop where
  core_le : core I ≤ r
  upper : r ≤ s+i+1
  nn : 0 ≤ Q
  initial : q μ s 0 h ≤ z.D i * Q
  second : ∀ l, total μ r (F.second l (p.p h)) ≤ z.D i * Q
  extra : ∀ l, total μ (r+2) (F.second l (p.p h)) ≤ z.D i * freq δ ^ 2 * Q

namespace Plan.Small
variable (H : z.Small δ) (p : Smoothing μ (freq δ) z.C)

include H

lemma orders (h : Jet I) (i r k : ℕ) (hk : k ≤ 1) (hl : core I ≤ r) (hr : r ≤ s+i+k) :
    OrderBounds z p h i r (freq δ ^ k * q μ s i h) := by
  have hD := zero_le_one.trans (z.hD i)
  have hf := H.freq_pos
  have hq := apply_nonneg (q μ s i) h
  refine ⟨hl,by omega,by positivity,?_,?_,?_⟩
  · exact (z.initial i h).trans (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left hq (one_le_pow₀ H.freq_one)) hD)
  · intro l
    exact ((total_mono μ hr _).trans (z.second i k (by omega) H.toRange p h l)).trans_eq
      (mul_assoc ..)
  · intro l
    exact ((total_mono μ (by omega : r+2 ≤ s+i+(k+2)) _).trans
      (z.second i (k+2) (by omega) H.toRange p h l)).trans_eq (by rw [pow_add]; ring)

lemma finite_low (h : Jet I) (l : Fin m) :
    LowSize ((F.motion l).finite (time δ) (F.second l (p.p h)))
      (z.finiteCost * q μ s 0 h) := by
  let P := F.motion l
  let f := F.second l (p.p h)
  have hs : InnerSupport f := F.second_support l (p.inner_support H.toRange h)
  have hf : ContDiff ℝ ∞ f := F.second_smooth _ (p.smooth h)
  have ht := H.tiny.trans (by norm_num : (1:ℝ)/64 ≤ 1/8)
  apply (z.field_low (P.finite_smooth hf _) (P.finite_support hs H.tpos.le ht)).mono
  have ha : total μ (2*bottom I+1) f ≤ z.D 0 * q μ s 0 h := by
    apply (total_mono μ (by have := z.high; unfold core at this; omega : 2*bottom I+1 ≤ s+0+0) f).trans
    simpa only [pow_zero,mul_one] using z.second 0 0 (by decide) H.toRange p h l
  apply (mul_le_mul_of_nonneg_left ((P.finite_total μ hf hs H.tpos ht (2*bottom I)).trans
    (mul_le_mul_of_nonneg_left ha (Motion.fullCost_nn _))) (zero_le_one.trans z.hU)).trans
  unfold Plan.finiteCost
  exact le_of_eq (by ring)

variable [Nonempty I] {i r : ℕ} {Q : ℝ}

lemma cell_bounds (hh : h ∈ onBall μ s (δ^16)) (o : OrderBounds z p h i r Q) (l : Fin m) :
    BoundsAt μ r (z.D 0 * time δ) (z.D i * (time δ + Q/time δ)) (F.left δ l) ∧
    BoundsAt μ r (z.D 0 * time δ) (z.D i * (time δ + Q/time δ)) (F.right δ (p.p h) l) := by
  have ht := H.tpos
  have hD := zero_le_one.trans (z.hD i)
  have hq := o.nn
  constructor
  · have he := H.left_eq l
    refine ⟨?_,?_,?_⟩
    · rw [Tight,he]; exact F.left_support δ l
    · rw [mass,he]
      exact H.left_total 0 l (by have := z.high; omega)
    · rw [mass,he]
      exact (H.left_total i l o.upper).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hD)
  · have he := H.right_eq p hh l
    refine ⟨?_,?_,?_⟩
    · rw [Tight,he]; exact F.right_support _ (p.inner_support H.toRange h) _
    · rw [mass,he]; exact H.right_base p hh _
    · rw [mass,he,Frame.rightField,total_scale μ (F.second_smooth _ (p.smooth h))
        (inv_nonneg.mpr ht.le)]
      apply (mul_le_mul_of_nonneg_left (o.second l) (inv_nonneg.mpr ht.le)).trans
      rw [mul_left_comm,← div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left ht.le) hD

lemma argument_bounds (hh : h ∈ onBall μ s (δ^16)) (o : OrderBounds z p h i r Q)
    (l : Fin m) (tail : List (Fin m)) (hl : tail.length ≤ m) :
    let U := (F.right δ (p.p h) l * F.left δ l)⁻¹ * word (tail.map (F.cell δ (p.p h)))
    Tight U ∧ SmallMap (asHomeo U) (displacement U) ∧
    LowSize (displacement U) (z.smallCost * time δ) ∧
    mass μ r U ≤ z.c.price r m * z.D i * (time δ + Q / time δ) := by
  have he : z.c.W * (z.c.price (core I) m * (z.D 0 * time δ)) ≤ 1 := by
    simpa only [Plan.smallCost,mul_assoc] using H.products
  obtain ⟨hA,hB⟩ := H.cell_bounds p hh o l
  have hc := z.c.argument o.core_le he hA hB (tail.map (F.cell δ (p.p h)))
    (by simpa only [List.length_map] using hl) (by
      intro v hv
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hv
      exact H.cell_bounds p hh o j)
  have hbase := mul_le_mul_of_nonneg_left hc.base z.c.w_pos.le
  refine ⟨hc.tight,z.c.chart _ hc.tight (hbase.trans he),
    (z.c.low _ hc.tight).mono ?_,hc.high.trans_eq ?_⟩
  · simpa only [Plan.smallCost,mul_assoc] using hbase
  · exact (mul_assoc ..).symm

end Plan.Small
end HaefligerThurston.Factor.Concrete
