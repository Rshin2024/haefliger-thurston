import Family.Base
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Difference quotients in the weighted curl calculation. -/
noncomputable section
namespace HTFamily

open Filter MeasureTheory Metric
open scoped Topology ContDiff

variable {d : ℕ}

/-- Forward difference in a coordinate direction, with a signed step. -/
def fdq (f : Scalar d) (j : I d) (t : ℝ) (x : E d) : ℝ :=
  (f (x + t • basis j) - f x) / t

lemma fdq_continuous {f : Scalar d} (hf : Continuous f) (j : I d) (t : ℝ) :
    Continuous (fdq f j t) := by
  unfold fdq
  exact ((hf.comp (continuous_id.add continuous_const)).sub hf).div_const _

lemma abs_fdq_le_any {f : Scalar d} {M : ℝ} (hf : ContDiff ℝ 1 f)
    (hM : 0 ≤ M) (hdf : ∀ x, ‖fderiv ℝ f x‖ ≤ M)
    (j : I d) (t : ℝ) (x : E d) : |fdq f j t x| ≤ M := by
  by_cases ht : t = 0
  · simpa [fdq, ht] using hM
  rw [fdq, abs_div, div_le_iff₀ (abs_pos.mpr ht)]
  have h := (convex_univ (𝕜 := ℝ) (E := E d)).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => hf.differentiable_one x) (fun x _ => hdf x)
    (Set.mem_univ x) (Set.mem_univ (x + t • basis j))
  simpa [Real.norm_eq_abs, norm_smul, basis] using h

lemma abs_fdq_le [NeZero d] {f : Scalar d} {M : ℝ} (hf : ContDiff ℝ 1 f)
    (hM : 0 ≤ M) (hdf : ∀ x, ‖fderiv ℝ f x‖ ≤ M)
    (j : I d) {t : ℝ} (_ht : 0 < t) (x : E d) : |fdq f j t x| ≤ M :=
  abs_fdq_le_any hf hM hdf j t x

private lemma fdq_forward {f : Scalar d} (hf : ContDiff ℝ 1 f)
    (j : I d) (x : E d) :
    Tendsto (fun t : ℝ => fdq f j t x) (𝓝[>] 0)
      (𝓝 (fderiv ℝ f x (basis j))) := by
  have h := ((hf.differentiable_one x).hasFDerivAt.hasLineDerivAt
    (basis j)).tendsto_slope_zero_right
  simpa only [fdq, div_eq_mul_inv, smul_eq_mul, mul_comm] using h

private lemma fdq_backward {f : Scalar d} (hf : ContDiff ℝ 1 f)
    (j : I d) (x : E d) :
    Tendsto (fun t : ℝ => fdq f j (-t) x) (𝓝[>] 0)
      (𝓝 (fderiv ℝ f x (basis j))) := by
  have h := ((hf.differentiable_one x).hasFDerivAt.hasLineDerivAt
    (-(basis j))).tendsto_slope_zero_right
  simpa only [fdq, div_eq_mul_inv, smul_eq_mul, neg_smul, smul_neg, inv_neg,
    neg_mul, mul_neg, mul_comm, map_neg, neg_neg] using h.neg

/-- The compactly supported second test confines all small-step integrands
to a fixed ball. Only local boundedness of the continuous weight is used. -/
theorem tendsto_integral_fdq [NeZero d] {f B w : Scalar d} {M L : ℝ}
    (hf : ContDiff ℝ 1 f) (hB : ContDiff ℝ 1 B) (hc : HasCompactSupport B)
    (hM : 0 ≤ M) (hL : 0 ≤ L) (hdf : ∀ x, ‖fderiv ℝ f x‖ ≤ M)
    (hw : ∀ x y, |w x - w y| ≤ L * dist x y) (j k : I d) :
    Tendsto (fun t : ℝ => ∫ x, w x * fdq f j t x * fdq B k (-t) x) (𝓝[>] 0)
      (𝓝 (∫ x, w x * fderiv ℝ f x (basis j) * fderiv ℝ B x (basis k))) := by
  have hwl : LipschitzWith ⟨L, hL⟩ w := LipschitzWith.of_dist_le_mul
    (fun x y => by rw [Real.dist_eq]; exact hw x y)
  have hwc := hwl.continuous
  obtain ⟨C, hC⟩ := (hc.fderiv ℝ).exists_bound_of_continuous
    (hB.continuous_fderiv one_ne_zero)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  obtain ⟨R, hR⟩ := (show IsCompact (tsupport B) from hc).isBounded.subset_closedBall
    (0 : E d)
  have hzero : ∀ x : E d, R < ‖x‖ → B x = 0 := by
    intro x hx
    apply image_eq_zero_of_notMem_tsupport
    intro h
    exact hx.not_ge (by simpa [Metric.mem_closedBall] using hR h)
  let S := closedBall (0 : E d) (R + 1)
  let g : E d → ℝ := fun x => |w x| * M * C
  have hg : Continuous g := (hwc.abs.mul continuous_const).mul continuous_const
  have hs : IsCompact S := isCompact_closedBall _ _
  refine tendsto_integral_filter_of_dominated_convergence
    (S.indicator g) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun t =>
      ((hwc.mul (fdq_continuous hf.continuous j t)).mul
        (fdq_continuous hB.continuous k (-t))).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show (0 : ℝ) < 1 from zero_lt_one))] with t ht ht'
    apply ae_of_all
    intro x
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx, Real.norm_eq_abs, abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (abs_fdq_le_any hf hM hdf j t x)
        (abs_nonneg _)) (abs_fdq_le_any hB hC0 hC k (-t) x)
        (abs_nonneg _) (mul_nonneg (abs_nonneg _) hM)
    · have hx' : R + 1 < ‖x‖ := by
        simpa [S, Metric.mem_closedBall] using hx
      have hn : ‖(-t) • basis k‖ ≤ 1 := by
        have htp : 0 < t := ht
        have htu : t < 1 := ht'
        simpa [norm_smul, basis, abs_of_pos htp] using htu.le
      have hy : R < ‖x + (-t) • basis k‖ := by
        have h := norm_sub_le (x + (-t) • basis k) ((-t) • basis k)
        rw [add_sub_cancel_right] at h
        linarith
      have hz : R < ‖x‖ := by linarith
      have hq : fdq B k (-t) x = 0 := by
        rw [fdq, hzero _ hy, hzero _ hz]
        simp
      rw [Set.indicator_of_notMem hx, hq]
      simp
  · exact (hg.continuousOn.integrableOn_compact hs).integrable_indicator hs.measurableSet
  · exact ae_of_all _ fun x =>
      ((tendsto_const_nhds (x := w x)).mul (fdq_forward hf j x)).mul
        (fdq_backward hB k x)

end HTFamily

