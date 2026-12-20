import Gap.GBase
import Mathlib.MeasureTheory.Integral.Prod

/-! The normalized moving interval preserves total square mass. -/
noncomputable section
namespace Gap
open MeasureTheory

theorem window_energy {N : ℝ} (hN : 0 < N) (x : H) :
    Integrable (fun u => N * ∫ t in Set.Ico u (u+1/N), (x t)^2) ∧
    (∫ u, N * ∫ t in Set.Ico u (u+1/N), (x t)^2) = ‖x‖^2 := by
  let g (t u : ℝ) := (Set.Ioc (t-1/N) t).indicator (fun _ => N * (x t)^2) u
  have meas : AEStronglyMeasurable (Function.uncurry g)
      ((volume : Measure ℝ).prod volume) := by
    have hs : MeasurableSet {p : ℝ × ℝ | p.1 - 1/N < p.2 ∧ p.2 ≤ p.1} :=
      (measurableSet_lt (measurable_fst.sub measurable_const) measurable_snd).inter
        (measurableSet_le measurable_snd measurable_fst)
    have h : Measurable (fun p : ℝ × ℝ => N * (x p.1)^2) :=
      measurable_const.mul (((Lp.stronglyMeasurable x).measurable.comp measurable_fst).pow_const 2)
    exact (h.indicator hs).aestronglyMeasurable
  have row (t : ℝ) : (∫ u, g t u) = (x t)^2 := by
    change (∫ u, (Set.Ioc (t-1/N) t).indicator (fun _ => N * (x t)^2) u) = _
    rw [integral_indicator measurableSet_Ioc, setIntegral_const,
      Real.volume_real_Ioc_of_le (sub_le_self _ (by positivity)), smul_eq_mul]
    field_simp
    ring
  have pos (t u : ℝ) : 0 ≤ g t u := Set.indicator_nonneg (fun _ _ => by positivity) _
  have hg : Integrable (Function.uncurry g) ((volume : Measure ℝ).prod volume) := by
    apply (integrable_prod_iff meas).mpr
    constructor
    · filter_upwards with t
      have hc : IntegrableOn (fun _ : ℝ => N * (x t)^2) (Set.Ioc (t-1/N) t) volume :=
        integrableOn_const measure_Ioc_lt_top.ne
      exact (integrable_indicator_iff measurableSet_Ioc).mpr hc
    · change Integrable (fun t => ∫ u, ‖g t u‖)
      simp only [Real.norm_of_nonneg (pos _ _), row]
      exact (Lp.memLp x).integrable_sq
  have col (u : ℝ) : (∫ t, g t u) = N * ∫ t in Set.Ico u (u+1/N), (x t)^2 := by
    rw [← integral_const_mul, ← integral_indicator measurableSet_Ico]
    apply integral_congr_ae
    filter_upwards with t
    simp only [g, Set.indicator, Set.mem_Ioc, Set.mem_Ico, sub_lt_iff_lt_add, and_comm]
  refine ⟨?_,?_⟩
  · simpa only [Function.uncurry_apply_pair, col] using hg.integral_prod_right
  · rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simpa only [row, col, Real.inner_apply, sq] using (integral_integral_swap hg).symm

end Gap
