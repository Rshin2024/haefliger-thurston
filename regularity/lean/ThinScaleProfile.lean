import ThinScaleInverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# A one-dimensional chart equal to a prescribed shrinking near zero

The radial cutoff has derivative of opposite sign to its argument.
This gives exactly the lower slope bound by the shrinking factor.
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Internal.Line
open Rapid Real Filter Set Metric
open scoped ContDiff

variable {d x : ℝ}

def radial (x : ℝ) := smoothTransition (2 - 16*x^2)
def core (x : ℝ) := radial x * x
def shrink (d x : ℝ) := x + (d-1)*core x

lemma radial_small (h : |x| ≤ 1/4) : radial x = 1 := by
  apply smoothTransition.one_of_one_le
  have he := sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2
  nlinarith

lemma radial_out (h : 1/2 ≤ |x|) : radial x = 0 := by
  apply smoothTransition.zero_of_nonpos
  have he := pow_le_pow_left₀ (by norm_num : 0 ≤ (1:ℝ)/2) h 2
  rw [sq_abs] at he
  linarith

lemma core_smooth : ContDiff ℝ ∞ core :=
  (smoothTransition.contDiff.comp (contDiff_const.sub
    (contDiff_const.mul (contDiff_id.pow 2)))).mul contDiff_id

lemma core_compact : HasCompactSupport core := by
  apply HasCompactSupport.intro (isCompact_closedBall (0:ℝ) (1/2))
  intro x hx
  rw [mem_closedBall_zero_iff,Real.norm_eq_abs] at hx
  rw [core,radial_out (not_le.mp hx).le,zero_mul]

lemma shrink_smooth (d : ℝ) : ContDiff ℝ ∞ (shrink d) :=
  contDiff_id.add (contDiff_const.mul core_smooth)

lemma shrink_near (d : ℝ) (h : |x| ≤ 1/4) : shrink d x = d*x := by
  rw [shrink,core,radial_small h]
  ring

lemma shrink_far (d : ℝ) (h : 1/2 ≤ |x|) : shrink d x = x := by
  rw [shrink,core,radial_out h,zero_mul,mul_zero,add_zero]

lemma shrink_move (hd : 0 < d) (he : d ≤ 1) (x : ℝ) : |shrink d x - x| ≤ 1 := by
  by_cases hx : 1/2 ≤ |x|
  · rw [shrink_far d hx,sub_self,abs_zero]
    exact zero_le_one
  rw [shrink,add_sub_cancel_left,core,abs_mul,abs_mul]
  have hr : |radial x| ≤ 1 := by
    rw [radial,abs_of_nonneg (smoothTransition.nonneg _)]
    exact smoothTransition.le_one _
  exact mul_le_one₀ (abs_le.mpr ⟨by linarith,by linarith⟩) (by positivity)
    (mul_le_one₀ hr (abs_nonneg _) (by linarith))

lemma core_deriv_le (x : ℝ) : deriv core x ≤ 1 := by
  let s := 2 - 16*x^2
  have hp : HasDerivAt (fun t : ℝ => 2 - 16*t^2) (-32*x) x := by
    convert! (((hasDerivAt_id' x).pow 2).const_mul (16:ℝ)).const_sub (2:ℝ) using 1
    ring
  have hr : HasDerivAt radial (deriv smoothTransition s * (-32*x)) x :=
    (((show ContDiff ℝ ∞ smoothTransition from smoothTransition.contDiff).differentiable (by simp) s).hasDerivAt).comp x hp
  have h := hr.mul (hasDerivAt_id' x)
  rw [show deriv core x = _ from h.deriv]
  have hx : 0 ≤ deriv smoothTransition s := smoothTransition.monotone.deriv_nonneg
  have hy : radial x ≤ 1 := smoothTransition.le_one _
  nlinarith [mul_nonneg hx (sq_nonneg x)]

lemma slope (he : d ≤ 1) (x : ℝ) : d ≤ deriv (shrink d) x := by
  have h := (hasDerivAt_id' x).add
    ((core_smooth.differentiable (by simp) x).hasDerivAt.const_mul (d-1))
  rw [show deriv (shrink d) x = _ from h.deriv]
  nlinarith [mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr (core_deriv_le x))]

lemma onto (d : ℝ) : Function.Surjective (shrink d) := by
  apply (shrink_smooth d).continuous.surjective
  · apply tendsto_id.congr'
    filter_upwards [eventually_ge_atTop (1/2:ℝ)] with x hx
    exact (shrink_far _ (hx.trans (le_abs_self _))).symm
  · apply tendsto_id.congr'
    filter_upwards [eventually_le_atBot (-1/2:ℝ)] with x hx
    exact (shrink_far _ (le_trans (by linarith : (1:ℝ)/2 ≤ -x) (neg_le_abs _))).symm

def iso (hd : 0 < d) (he : d ≤ 1) : ℝ ≃ₜ ℝ :=
  (StrictMono.orderIsoOfSurjective (shrink d)
    (strictMono_of_deriv_pos (fun x => hd.trans_le (slope he x))) (onto d)).toHomeomorph

def chart (hd : 0 < d) (he : d ≤ 1) : Spatial ℝ where
  perm := (iso hd he).toEquiv
  smooth := shrink_smooth d
  inverse := (iso hd he).contDiff_symm_deriv
    (fun x => (hd.trans_le (slope he x)).ne')
    (fun x => ((shrink_smooth d).differentiable (by simp) x).hasDerivAt) (shrink_smooth d)

lemma chart_apply (hd : 0 < d) (he : d ≤ 1) (x : ℝ) : (chart hd he).perm x = shrink d x := rfl

end HaefligerThurston.ThinArray.Internal.Line
