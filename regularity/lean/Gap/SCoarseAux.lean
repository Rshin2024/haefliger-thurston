import Gap.SBase
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Integrating a bounded scalar trace on the quadratic sublevel set. -/
namespace Gap.S

open MeasureTheory Set

variable {N X Y : ℝ} {A : Mat ℝ}

private theorem integrated_trace_on {s : Set ℝ}
    (hn : 1 ≤ N) (hs : volume s < ⊤)
    (eqn : trc N A = N * ∫ x, traceAt N A x)
    (bound : ∀ x, |traceAt N A x| ≤ 7 * X)
    (supp : ∀ ⦃x⦄, traceAt N A x ≠ 0 → x ∈ s) :
    |trc N A| ≤ N * (7 * X * volume.real s) := by
  have hz : ∀ x, x ∉ s → traceAt N A x = 0 :=
    fun x hx => not_ne_iff.mp fun h => hx (supp h)
  have hN : 0 ≤ N := zero_le_one.trans hn
  rw [eqn, abs_mul, abs_of_nonneg hN, ← Real.norm_eq_abs,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  apply mul_le_mul_of_nonneg_left _ hN
  apply norm_setIntegral_le_of_norm_le_const hs
  intro x _
  rw [Real.norm_eq_abs]
  exact bound x

private theorem region_subset : region A N X ⊆ Icc (-6) 6 :=
  fun _ h => abs_le.mp h.1

theorem trc_trivial_of_support (hn : 1 ≤ N)
    (eqn : trc N A = N * ∫ x, traceAt N A x)
    (bound : ∀ x, |traceAt N A x| ≤ 7 * X)
    (supp : ∀ ⦃x⦄, traceAt N A x ≠ 0 → x ∈ region A N X) :
    |trc N A| ≤ 84 * X * N := by
  have h := integrated_trace_on (s := Icc (-6) 6) hn isCompact_Icc.measure_lt_top
    eqn bound (fun _ hx => region_subset (supp hx))
  refine h.trans_eq ?_
  rw [Real.volume_real_Icc_of_le (by norm_num)]
  ring

private theorem coarse_arithmetic (hn : 1 ≤ N) (hX : 1 ≤ X) (hy : 0 < Y) :
    N * (7 * X * (16 * Real.sqrt ((7*X/N) / Y))) ≤
      4096 * X^2 * Real.sqrt N / Real.sqrt Y := by
  have hx : 0 < X := zero_lt_one.trans_le hX
  have hs : Real.sqrt (7 * X) ≤ 7 * X :=
    Real.sqrt_le_self_iff.mpr (Or.inr (by linarith))
  rw [Real.sqrt_div' _ hy.le, Real.sqrt_div' _ (zero_le_one.trans hn)]
  calc
    _ = 112 * X * Real.sqrt (7 * X) * (N / Real.sqrt N) / Real.sqrt Y := by ring
    _ = 112 * X * Real.sqrt (7 * X) * Real.sqrt N / Real.sqrt Y := by rw [Real.div_sqrt]
    _ ≤ 112 * X * (7 * X) * Real.sqrt N / Real.sqrt Y := by gcongr
    _ = 784 * X^2 * Real.sqrt N / Real.sqrt Y := by ring
    _ ≤ 4096 * X^2 * Real.sqrt N / Real.sqrt Y := by gcongr; norm_num

theorem trc_coarse_of_support (hn : 1 ≤ N) (hX : 1 ≤ X) (hne : A.a ≠ A.d)
    (eqn : trc N A = N * ∫ x, traceAt N A x)
    (bound : ∀ x, |traceAt N A x| ≤ 7 * X)
    (supp : ∀ ⦃x⦄, traceAt N A x ≠ 0 → x ∈ region A N X)
    (mass : volume.real (region A N X) ≤
      16 * Real.sqrt ((7*X/N) / |A.a-A.d|)) :
    |trc N A| ≤ 4096 * X^2 * Real.sqrt N / Real.sqrt |A.a-A.d| := by
  have hs : volume (region A N X) < ⊤ :=
    (measure_mono region_subset).trans_lt isCompact_Icc.measure_lt_top
  refine (integrated_trace_on hn hs eqn bound supp).trans ?_
  refine le_trans ?_ (coarse_arithmetic hn hX (abs_pos.mpr (sub_ne_zero.mpr hne)))
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left mass (mul_nonneg (by norm_num) (zero_le_one.trans hX)))
    (zero_le_one.trans hn)

end Gap.S
