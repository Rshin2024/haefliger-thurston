import CollarSmall

/-!
# The same rescaled pair satisfies all fixed-order estimates

The two uniform estimates are for low orders and allow a fixed
Sobolev embedding shift. The Sobolev estimates have identical high
indices on the input and output.
-/

noncomputable section
namespace HaefligerThurston.Collar.Sobolev
open MeasureTheory Metric Set Rapid
open HaefligerThurston.Factor.Coordinates HaefligerThurston.Factor.Geometry
open HaefligerThurston.Factor.Geometry.Data
open scoped ContDiff

variable {I : Type} [Fintype I] [DecidableEq I]
  (μ : Measure (Space I)) [μ.IsAddHaarMeasure]
  {n m : ℕ} {f : Space I → Space I} {g h : Diff (Space I)} {M : ℝ}


def PairBound (μ : Measure (Space I)) (s n : ℕ) (K d : ℝ) (g : Diff (Space I))
    (z : Diff (Space I) × Diff (Space I)) :=
  gauge z.1 n ≤ K*d ∧
  gauge z.2 n ≤ K*gauge g (s+n)/d^8 ∧
  H μ (s+n) z.1 ≤ K ∧
  H μ (s+n) z.2 ≤ K*(1+H μ (s+n) g)/d^8

lemma numeric {u v h a w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (ha : 0 ≤ a)
    (h₀ : 0 ≤ h) {d : ℝ} (hd : 0 < d) (hx : d ≤ 1)
    (he : u*(1+v*a) ≤ w) :
    u*(1 + v*(a*h)/d^8) ≤ w*(1+h)/d^8 := by
  have d8 : d^8 ≤ 1 := pow_le_one₀ hd.le hx
  apply le_trans _ (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right he (by linarith : 0 ≤ 1+h)) (by positivity))
  rw [le_div_iff₀ (by positivity : 0 < d^8),mul_assoc,add_mul,div_mul_cancel₀ _
    (by positivity : d^8 ≠ 0),one_mul,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hu
  linarith [mul_nonneg hv ha]

namespace UnitEstimate
variable {μ} {J : ℕ} (P : UnitEstimate μ J) {d : ℝ}

theorem transfer (n : ℕ) :
    ∃ p : Budget, ∀ (r : Radius) (b : Param) (g : Diff (Space I))
      (z : Diff (Space I) × Diff (Space I)) (d : ℝ),
      0 < d → d ≤ P.limit → d ≤ P.cut n → P.Controls r g d z →
      PairBound μ P.s n (p.val b) d g (transport I r b z.1,transport I r b z.2) := by
  obtain ⟨p,hp⟩ := simultaneous μ n
  obtain ⟨q,hq⟩ := simultaneous μ (P.s+n)
  let L := P.price n
  let R := P.s+n
  let D := linearPrice I R
  let W := max (1+L) (max (L*3^R) (1+L*D))
  let c := (p.sum q).product (Budget.constant W)
  have hL : 0 < L := (P.pos.2.2 _).2
  have hD : 0 ≤ D := linearPrice_nn _ _
  refine ⟨c,?_⟩
  intro r b g z d hd hu hcut hz
  obtain ⟨a₁,a₂,f₁,f₂,t⟩ := hz
  obtain ⟨j,k,u,v⟩ := t n hcut
  have le := hu.trans P.limit_le
  have cp (w : ℝ) (hw : 0 ≤ w) (e : w ≤ W) : p.val b * w ≤ c.val b :=
    (mul_le_mul ((le_add_of_nonneg_right (q.nn b)).trans (p.sum_le q b))
      (e.trans (Budget.constant_le W b)) hw (Budget.nn ..)).trans_eq (Budget.product_val ..).symm
  have cq (w : ℝ) (hw : 0 ≤ w) (e : w ≤ W) : q.val b * w ≤ c.val b :=
    (mul_le_mul ((le_add_of_nonneg_left (p.nn b)).trans (p.sum_le q b))
      (e.trans (Budget.constant_le W b)) hw (Budget.nn ..)).trans_eq (Budget.product_val ..).symm
  refine ⟨?_,?_,?_,?_⟩
  · apply (hp r b _ a₁ f₁).1.trans
    apply (mul_le_mul_of_nonneg_left j (p.nn b)).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (cp L hL.le
      ((le_add_of_nonneg_left zero_le_one).trans (le_max_left ..))) hd.le
  · apply (hp r b _ a₂ f₂).1.trans
    apply (mul_le_mul_of_nonneg_left k (p.nn b)).trans
    have a := mul_le_mul_of_nonneg_left (shrink_gauge r g R) hL.le
    apply (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right a
      (show 0 ≤ d^8 by positivity)) (p.nn b)).trans
    rw [← mul_div_assoc, ← mul_assoc L, ← mul_assoc]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (cp (L*3^R) (by positivity)
        ((le_max_left ..).trans (le_max_right ..))) (gauge_nn ..)) (by positivity)
  · apply (hq r b _ a₁ f₁).2.trans
    apply (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (u.trans (mul_le_of_le_one_right hL.le le))) (q.nn b)).trans
    exact cq (1+L) (by positivity) (le_max_left ..)
  · apply (hq r b _ a₂ f₂).2.trans
    have w := v.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (H_shrink μ r g R) hL.le) (show 0 ≤ d^8 by positivity))
    apply (mul_le_mul_of_nonneg_left (add_le_add le_rfl w) (q.nn b)).trans
    exact numeric (q.nn b) hL.le hD (H_nn μ R g) hd le
      (cq (1+L*D) (by positivity) ((le_max_right ..).trans (le_max_right ..)))

end UnitEstimate
end HaefligerThurston.Collar.Sobolev
