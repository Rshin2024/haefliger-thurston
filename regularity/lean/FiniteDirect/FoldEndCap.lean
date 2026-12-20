import FiniteDirect.Order
import FiniteDirect.FoldWall
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! A smooth monotone cap on a closed interval with one distinguished
end. It is the identity very near that end. A small amount of the
identity will be retained elsewhere for strict positivity of the derivative. -/
noncomputable section
namespace FiniteTransport.Box.Fold
open Filter Set
open scoped ContDiff Topology

variable {a b δ x y : ℝ} {L H : Prop}

structure Cap (a b δ : ℝ) (L H : Prop) where
  f : ℝ → ℝ
  smooth : ContDiff ℝ ∞ f
  mono : Monotone f
  maps : MapsTo f (Icc a b) (Icc a b)
  fixed : ∀ z, (L ∧ z = a) ∨ (H ∧ z = b) → ∀ᶠ w in 𝓝 z, f w = w
  near : ∀ z ∈ Icc a b, (L ∧ f z ≤ a+δ/4) ∨ (H ∧ b-δ/4 ≤ f z)

namespace Cap
variable {w : ℝ}

private def ramp (w x : ℝ) := Real.smoothTransition (2*x/w-1)

private def taper (w x : ℝ) := x + ramp w x * (w-x)

private lemma smooth_taper (w : ℝ) : ContDiff ℝ ∞ (taper w) := by
  have hr : ContDiff ℝ ∞ (ramp w) := by
    unfold ramp
    apply Real.smoothTransition.contDiff.comp
    simp only [div_eq_mul_inv]
    exact ((contDiff_const.mul contDiff_id).mul contDiff_const).sub contDiff_const
  exact contDiff_id.add (hr.mul (contDiff_const.sub contDiff_id))

private lemma taper_eq (hw : 0 < w) (hx : w ≤ x) : taper w x = w := by
  have hh : 1 ≤ 2*x/w-1 := by rw [le_sub_iff_add_le,le_div_iff₀ hw]; linarith
  rw [taper,ramp,Real.smoothTransition.one_of_one_le hh,one_mul,add_sub_cancel]

private lemma taper_le (hw : 0 < w) (x : ℝ) : taper w x ≤ w := by
  rcases le_total w x with hx|hx
  · exact (taper_eq hw hx).le
  rw [taper]
  exact (add_le_add_right (mul_le_of_le_one_left (sub_nonneg.mpr hx)
    (Real.smoothTransition.le_one _)) _).trans_eq (add_sub_cancel _ _)

private lemma taper_nn (hw : 0 < w) (hx : 0 ≤ x) : 0 ≤ taper w x := by
  rcases le_total w x with h|h
  · rw [taper_eq hw h]
    exact hw.le
  exact add_nonneg hx (mul_nonneg (Real.smoothTransition.nonneg _) (sub_nonneg.mpr h))

private lemma taper_mono (hw : 0 < w) : Monotone (taper w) := by
  intro x y h
  rcases le_total w y with hy|hy
  · exact (taper_le hw x).trans_eq (taper_eq hw hy).symm
  have hr : ramp w x ≤ ramp w y := Real.smoothTransition.monotone
    (sub_le_sub (div_le_div_of_nonneg_right (by linarith) hw.le) le_rfl)
  have hx : ramp w x ≤ 1 := Real.smoothTransition.le_one _
  rw [taper,taper]
  linarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hx),
    mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hr)]

private lemma taper_small (hw : 0 < w) (hx : x < w/2) : taper w x = x := by
  have hh : 2*x/w-1 ≤ 0 := sub_nonpos.mpr ((div_le_one hw).mpr (by linarith))
  rw [taper,ramp,Real.smoothTransition.zero_of_nonpos hh,zero_mul,add_zero]

theorem obtain_cap (hab : a < b) (hδ : 0 < δ) (hone : (L ∧ ¬ H) ∨ (¬ L ∧ H)) :
    Nonempty (Cap a b δ L H) := by
  let w := min (b-a) (δ/4)
  have hw : 0 < w := lt_min (sub_pos.mpr hab) (by positivity)
  have hs : w ≤ b-a := min_le_left _ _
  have hd : w ≤ δ/4 := min_le_right _ _
  rcases hone with h|h
  · refine ⟨fun x => a + taper w (x-a),contDiff_const.add
      ((smooth_taper w).comp (contDiff_id.sub contDiff_const)),?_,?_,?_,?_⟩
    · exact fun _ _ he => add_le_add_right ((taper_mono hw) (sub_le_sub he le_rfl)) _
    · intro x hx
      have hp := taper_nn hw (sub_nonneg.mpr hx.1)
      have hq := taper_le hw (x-a)
      exact ⟨by linarith,by linarith⟩
    · rintro z (⟨_,he⟩|⟨e,_⟩)
      · subst z
        filter_upwards [gt_mem_nhds (show a < a+w/2 by linarith)] with y hy
        have hy' : y < a+w/2 := hy
        rw [taper_small hw (show y-a < w/2 by linarith),add_sub_cancel]
      exact False.elim (h.2 e)
    exact fun _ _ => Or.inl ⟨h.1,add_le_add_right ((taper_le hw _).trans hd) _⟩
  refine ⟨fun x => b - taper w (b-x),contDiff_const.sub
    ((smooth_taper w).comp (contDiff_const.sub contDiff_id)),?_,?_,?_,?_⟩
  · exact fun _ _ he => sub_le_sub le_rfl ((taper_mono hw) (sub_le_sub le_rfl he))
  · intro x hx
    have hp := taper_nn hw (sub_nonneg.mpr hx.2)
    have hq := taper_le hw (b-x)
    exact ⟨by linarith,by linarith⟩
  · rintro z (⟨e,_⟩|⟨_,he⟩)
    · exact False.elim (h.1 e)
    subst z
    filter_upwards [lt_mem_nhds (show b-w/2 < b by linarith)] with y hy
    have hy' : b-w/2 < y := hy
    rw [taper_small hw (show b-y < w/2 by linarith),sub_sub_cancel]
  exact fun _ _ => Or.inr ⟨h.2,sub_le_sub le_rfl ((taper_le hw _).trans hd)⟩

lemma damp (C : Cap a b δ L H) {c : ℝ} (hc : 0 ≤ c) (hu : c < 1)
    (h : (1-c)*(b-a) < δ/2) (hp : 0 < δ) (hx : x ∈ Icc a b) :
    (L ∧ x + c * (C.f x - x) < a+δ) ∨ (H ∧ b-δ < x + c * (C.f x - x)) := by
  rcases C.near x hx with hl|hh
  · left
    refine ⟨hl.1,?_⟩
    linarith [mul_le_mul_of_nonneg_left hl.2 hc,
      mul_le_mul_of_nonneg_left hx.2 (sub_nonneg.mpr hu.le),
      mul_nonneg (sub_nonneg.mpr hu.le) hp.le]
  right
  refine ⟨hh.1,?_⟩
  linarith [mul_le_mul_of_nonneg_left hh.2 hc,
    mul_le_mul_of_nonneg_left hx.1 (sub_nonneg.mpr hu.le),
    mul_nonneg (sub_nonneg.mpr hu.le) hp.le]

end Cap
end FiniteTransport.Box.Fold
