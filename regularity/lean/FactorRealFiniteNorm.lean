import FactorRealFinitePoint

/-!
# Tame norm and first-order error of the finite affine bracket

The difference quotient costs one derivative, and its difference
from the infinitesimal bracket costs two derivatives times t.
-/

noncomputable section
namespace HaefligerThurston.Factor.Concrete.Motion
open MeasureTheory Set Metric Coordinates Geometry.Data
open scoped ContDiff

variable {I : Type} [Fintype I] [DecidableEq I] (μ : Measure (Space I)) [μ.IsAddHaarMeasure]
  (P : Motion I) {f : Space I → Space I} {t : ℝ}

def sizeCost (I : Type) [Fintype I] (r : ℕ) := (1+linCost r)*(3*segmentCost I+1)
def errorCost (I : Type) [Fintype I] (r : ℕ) :=
  quadCost r + linCost r * (3*segmentCost I) + 9*segmentCost I

omit [DecidableEq I] in
lemma sizeCost_nn (r : ℕ) : 0 ≤ sizeCost I r := by
  have := linCost_nn r
  have := segmentCost_nn (I:=I)
  unfold sizeCost
  positivity

omit [DecidableEq I] in
lemma errorCost_nn (r : ℕ) : 0 ≤ errorCost I r := by
  have := quadCost_nn r
  have := linCost_nn r
  have := segmentCost_nn (I:=I)
  unfold errorCost
  positivity

lemma jump_bound (hf : ContDiff ℝ ∞ f) (hs : InnerSupport f)
    (ht : 0 < t) (hu : t ≤ 1/8) (r : ℕ) :
    L2Bound μ (jetJump f (P.travel t) r) (segmentCost I * (3*t) * orderNorm μ (r+1) f) := by
  have hz := fun x hx => (P.jump_zero hs ht.le hu r x hx).1
  have hB := isCompact_closedBall (0:Space I) 2
  exact ⟨jetJump_continuous hf (P.travel_smooth t) r,HasCompactSupport.intro hB hz,
    segment_jump μ hB hf hs.two.compact (P.travel_smooth t) (P.travel_small ht.le hu)
      (by positivity) (P.travel_bound ht.le) r hz⟩

lemma second_bound (hf : ContDiff ℝ ∞ f) (hs : InnerSupport f)
    (ht : 0 < t) (hu : t ≤ 1/8) (r : ℕ) :
    L2Bound μ (secondJump f (P.travel t) r)
      (segmentCost I * (3*t)^2 * orderNorm μ (r+2) f) := by
  have hz := fun x hx => (P.jump_zero hs ht.le hu r x hx).2
  have hB := isCompact_closedBall (0:Space I) 2
  exact ⟨secondJump_continuous hf (P.travel_smooth t).continuous r,HasCompactSupport.intro hB hz,
    secondJump_size μ hB hf hs.two.compact (P.travel_smooth t) (P.travel_small ht.le hu)
      (P.travel_bound ht.le) r hz⟩

omit [μ.IsAddHaarMeasure] in
lemma component_bound (hf : ContDiff ℝ ∞ f) (hs : InnerSupport f) (r : ℕ) :
    L2Bound μ (fun x => ‖components I f r x‖) (orderNorm μ r f) :=
  ⟨(components_smooth hf r).continuous.norm,(component_compact hs.two.compact r).norm,le_rfl⟩

theorem finite_order (hf : ContDiff ℝ ∞ f) (hs : InnerSupport f)
    (ht : 0 < t) (hu : t ≤ 1/8) (r : ℕ) :
    orderNorm μ r (P.finite t f) ≤ sizeCost I r * total μ (r+1) f := by
  have hl := linCost_nn r
  have hd := segmentCost_nn (I:=I)
  have a := (P.jump_bound μ hf hs ht hu r).scale (by positivity : 0 ≤ 1+linCost r)
  have b := (component_bound μ hf hs r).scale (by positivity : 0 ≤ (1+linCost r)*t)
  have h := (a.add b).certify (P.finite_point hf ht hu r)
  rw [order_scale μ (P.finite_smooth hf t) ht.le] at h
  apply le_of_mul_le_mul_left _ ht
  apply h.trans
  apply (add_le_add
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (order_le_total μ le_rfl _) (by positivity)) (by positivity))
    (mul_le_mul_of_nonneg_left (order_le_total μ (Nat.le_succ r) _) (by positivity))).trans
  unfold sizeCost
  exact le_of_eq (by ring)

theorem finite_error (hf : ContDiff ℝ ∞ f) (hs : InnerSupport f)
    (ht : 0 < t) (hu : t ≤ 1/8) (r : ℕ) :
    orderNorm μ r (P.finite t f - P.bracket f) ≤ errorCost I r * t * total μ (r+2) f := by
  have hl := linCost_nn r
  have hq := quadCost_nn r
  have hd := segmentCost_nn (I:=I)
  have a := (component_bound μ hf hs r).scale (by positivity : 0 ≤ quadCost r*t^2)
  have b := (P.jump_bound μ hf hs ht hu r).scale (by positivity : 0 ≤ linCost r*t)
  have c := P.second_bound μ hf hs ht hu r
  have h := ((a.add b).add c).certify (P.finite_error_point hf ht hu r)
  have hc : ContDiff ℝ ∞ (P.finite t f - P.bracket f) :=
    (P.finite_smooth hf t).sub (P.bracket_smooth hf)
  rw [order_scale μ hc ht.le] at h
  apply le_of_mul_le_mul_left _ ht
  apply h.trans
  apply (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (order_le_total μ (by omega : r ≤ r+2) f) (by positivity))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (order_le_total μ (Nat.le_succ (r+1)) _) (by positivity)) (by positivity)))
    (mul_le_mul_of_nonneg_left (order_le_total μ le_rfl _) (by positivity))).trans
  unfold errorCost
  exact le_of_eq (by ring)

def fullCost (I : Type) [Fintype I] (r : ℕ) :=
  ∑ k ∈ Finset.range (r+1), sizeCost I k

omit [DecidableEq I] in
lemma fullCost_nn (r : ℕ) : 0 ≤ fullCost I r := Finset.sum_nonneg (fun _ _ => sizeCost_nn _)

theorem finite_total (hf : ContDiff ℝ ∞ f) (hs : InnerSupport f)
    (ht : 0 < t) (hu : t ≤ 1/8) (r : ℕ) :
    total μ r (P.finite t f) ≤ fullCost I r * total μ (r+1) f := by
  rw [fullCost,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro k hk
  exact (P.finite_order μ hf hs ht hu k).trans (mul_le_mul_of_nonneg_left
    (total_mono μ (Nat.succ_le_succ (Nat.le_of_lt_succ (Finset.mem_range.mp hk))) f)
    (sizeCost_nn _))

end HaefligerThurston.Factor.Concrete.Motion
