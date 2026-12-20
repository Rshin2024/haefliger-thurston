import Gap.GInterval
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Dyadic interval energies for continuous compactly supported inputs

Continuity gives convergence of the averages at each point. A common
bound on the function and a fixed enlargement of its support give an
integrable majorant for the squared averages.
-/
noncomputable section
namespace Gap
open MeasureTheory Filter Metric
open scoped Topology InnerProductSpace

private theorem mean_error {x : H} {f : ℝ → ℝ}
    (hf : Integrable f) (hx : ⇑x =ᵐ[volume] f) {N : ℝ} (hN : 0 < N)
    (u a M : ℝ) (hb : ∀ t ∈ Set.Ico u (u+1/N), ‖f t - a‖ ≤ M) :
    ‖mean N x u - a‖ ≤ M := by
  have hv : volume.real (Set.Ico u (u+1/N)) = 1/N := by
    rw [Real.volume_real_Ico_of_le (le_add_of_nonneg_right (by positivity)),
      add_sub_cancel_left]
  have he : mean N x u - a = N * ∫ t in Set.Ico u (u+1/N), (f t - a) := by
    have hi : IntegrableOn (fun _ : ℝ => a) (Set.Ico u (u+1/N)) :=
      integrableOn_const measure_Ico_lt_top.ne
    have hxf : (∫ t in Set.Ico u (u+1/N), x t) = ∫ t in Set.Ico u (u+1/N), f t :=
      integral_congr_ae (ae_restrict_of_ae hx)
    rw [mean,hxf,integral_sub hf.integrableOn hi,setIntegral_const,hv,smul_eq_mul,mul_sub]
    field_simp
  rw [he,norm_mul,Real.norm_of_nonneg hN.le]
  have hh := norm_setIntegral_le_of_norm_le_const
    (μ := volume) (f := fun t => f t - a) measure_Ico_lt_top hb
  rw [hv] at hh
  exact (mul_le_mul_of_nonneg_left hh hN.le).trans_eq (by field_simp)

private lemma window_dist {u N t : ℝ} (ht : t ∈ Set.Ico u (u+1/N)) :
    dist t u < 1/N := by
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ht.1)]
  exact (sub_lt_iff_lt_add').mpr ht.2

private theorem dyadic_mean_limit {x : H} {f : ℝ → ℝ}
    (hc : Continuous f) (hf : Integrable f) (hx : ⇑x =ᵐ[volume] f) (u : ℝ) :
    Tendsto (fun j : ℕ => mean ((2:ℝ)^j) x u) atTop (𝓝 (f u)) := by
  have hw : Tendsto (fun j : ℕ => 1 / (2:ℝ)^j) atTop (𝓝 0) := by
    simpa only [one_div_pow] using
      tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num)
        (show (1:ℝ)/2 < 1 by norm_num)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,close⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := u))
    (ε/2) (half_pos hε)
  filter_upwards [hw.eventually (gt_mem_nhds hδ)] with j hj
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (mean_error hf hx (by positivity) u (f u) (ε/2) ?_)
    (half_lt_self hε)
  intro t ht
  rw [← dist_eq_norm]
  exact (close ((window_dist ht).trans hj)).le

theorem tendsto_B_compact (x : H) (f : ℝ → ℝ) (hf : Continuous f)
    (hs : HasCompactSupport f) (hx : ⇑x =ᵐ[volume] f) :
    Tendsto (fun j : ℕ => B ((2:ℝ)^j) x x) atTop (𝓝 (‖x‖^2)) := by
  have hi : Integrable f := hf.integrable_of_hasCompactSupport hs
  obtain ⟨M,hM⟩ := hs.exists_bound_of_continuous hf
  have hk : IsCompact (tsupport f) := hs
  obtain ⟨R,hR⟩ := hk.isBounded.subset_closedBall (0:ℝ)
  let s := closedBall (0:ℝ) (R+1)
  let bound := s.indicator (fun _ => M*M)
  have hb : Integrable bound := by
    apply (integrable_indicator_iff isClosed_closedBall.measurableSet).mpr
    exact integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne
  have hnorm : ‖x‖^2 = ∫ u, x u * x u := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    simp only [Real.inner_apply]
  rw [hnorm]
  unfold B
  refine tendsto_integral_of_dominated_convergence bound ?_ hb ?_ ?_
  · intro j
    exact ((mean_continuous _ x).mul (mean_continuous _ x)).aestronglyMeasurable
  · intro j
    refine Eventually.of_forall fun u => ?_
    by_cases hu : u ∈ s
    · have h : ‖mean ((2:ℝ)^j) x u‖ ≤ M := by
        simpa only [sub_zero] using mean_error hi hx (show 0 < (2:ℝ)^j by positivity)
          u 0 M (fun t _ => by simpa only [sub_zero] using hM t)
      rw [norm_mul,show bound u = M*M from Set.indicator_of_mem hu _]
      exact mul_self_le_mul_self (norm_nonneg _) h
    · have hw : 1 / (2:ℝ)^j ≤ 1 :=
        one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
          (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) |>.trans (by simp)
      have ho (t : ℝ) (ht : t ∈ Set.Ico u (u+1/(2:ℝ)^j)) : f t = 0 := by
        by_contra hne
        have htR := hR (subset_closure (show t ∈ Function.support f from hne))
        apply hu
        apply mem_closedBall.mpr
        rw [add_comm R]
        exact (dist_triangle u t 0).trans
          (add_le_add ((dist_comm u t).trans_le ((window_dist ht).le.trans hw))
            (mem_closedBall.mp htR))
      have hz := mean_error hi hx (show 0 < (2:ℝ)^j by positivity) u 0 0
        (fun t ht => by rw [ho t ht,sub_zero,norm_zero])
      rw [sub_zero] at hz
      have e := norm_eq_zero.mp (le_antisymm hz (norm_nonneg _))
      rw [e,zero_mul,norm_zero,show bound u = 0 from Set.indicator_of_notMem hu _]
  · filter_upwards [hx] with u hu
    rw [hu]
    exact (dyadic_mean_limit hf hi hx u).mul (dyadic_mean_limit hf hi hx u)

end Gap
