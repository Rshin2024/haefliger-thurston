import Family.ABase
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-! A single integrable majorant bounds each coordinate of the pairing.
The resulting real sequence has a limit along the fixed ultrafilter. -/
noncomputable section
namespace HTFamily.A
open Filter MeasureTheory Metric
open scoped Topology

variable {d : ℕ} {u v : Weight d}

private lemma prod_majorant (hu : signal u) (hv : signal v) :
    ∃ F : Scalar d, Integrable F ∧ ∀ n x, ‖u n x * v n x‖ ≤ F x := by
  obtain ⟨_, C, hC, bu, su⟩ := hu
  obtain ⟨_, D, _, bv, _⟩ := hv
  refine ⟨(closedBall (0 : E d) C).indicator (fun _ => C * D), ?_, ?_⟩
  · rw [integrable_indicator_iff measurableSet_closedBall]
    exact integrableOn_const (isCompact_closedBall (0 : E d) C).measure_lt_top.ne
  intro n x
  by_cases hx : x ∈ closedBall (0 : E d) C
  · rw [Set.indicator_of_mem hx, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (bu n x) (bv n x) (abs_nonneg _) (zero_le_one.trans hC)
  · rw [Set.indicator_of_notMem hx]
    rw [mem_closedBall_zero_iff] at hx
    rw [su n x (lt_of_not_ge hx), zero_mul, norm_zero]

theorem prod_integrable (hu : signal u) (hv : signal v) (n : ℕ) :
    Integrable (fun x => u n x * v n x) := by
  obtain ⟨_, hF, bound⟩ := prod_majorant hu hv
  exact hF.mono' ((hu.1 n).mul (hv.1 n)).aestronglyMeasurable
    (Eventually.of_forall (bound n))

theorem sdot_lim (hu : signal u) (hv : signal v) :
    Tendsto (fun n => ∫ x, u n x * v n x) uf (𝓝 (sdot u v)) := by
  obtain ⟨F, hF, bound⟩ := prod_majorant hu hv
  let s : ℕ → ℝ := fun n => ∫ x, u n x * v n x
  have ball : closedBall (0 : ℝ) (∫ x, F x) ∈ (hyperfilter ℕ).map s := by
    rw [Ultrafilter.mem_map]
    change ∀ᶠ n in uf, s n ∈ closedBall (0 : ℝ) (∫ x, F x)
    refine Eventually.of_forall fun n => mem_closedBall_zero_iff.mpr ?_
    exact norm_integral_le_of_norm_le hF (Eventually.of_forall (bound n))
  obtain ⟨a, _, ha⟩ := (isCompact_closedBall _ _).ultrafilter_le_nhds' _ ball
  exact tendsto_nhds_limUnder ⟨a, ha⟩


variable {w : Weight d}

theorem sdot_add (hu : signal u) (hv : signal v) (hw : signal w) :
    sdot (u + v) w = sdot u w + sdot v w := by
  unfold sdot
  apply Tendsto.limUnder_eq
  refine ((sdot_lim hu hw).add (sdot_lim hv hw)).congr (fun n => ?_)
  change (∫ x, u n x * w n x) + (∫ x, v n x * w n x) =
    ∫ x, (u n x + v n x) * w n x
  rw [← integral_add (prod_integrable hu hw n) (prod_integrable hv hw n)]
  simp only [add_mul]

theorem sdot_smul (hu : signal u) (hv : signal v) (a : ℝ) :
    sdot (a • u) v = a * sdot u v := by
  unfold sdot
  apply Tendsto.limUnder_eq
  refine ((sdot_lim hu hv).const_mul a).congr (fun n => ?_)
  change a * (∫ x, u n x * v n x) = ∫ x, a * u n x * v n x
  simp only [mul_assoc, integral_const_mul]

theorem sdot_symm (u v : Weight d) : sdot u v = sdot v u := by
  unfold sdot
  simp only [mul_comm (u _ _) (v _ _)]

theorem sdot_nonneg (hu : signal u) : 0 ≤ sdot u u := by
  exact ge_of_tendsto' (sdot_lim hu hu) fun n =>
    integral_nonneg fun x => mul_self_nonneg (u n x)

end HTFamily.A

