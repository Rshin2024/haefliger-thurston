import Pair.WBase

/-! Summing cellwise curl bounds including the error from a slowly varying mask. -/
noncomputable section
namespace HTPair
open MeasureTheory Filter
open scoped Topology

variable {d : Shape}

private theorem r_sum_int {ι : Type} [Fintype ι] (f : ι → Scalar d) (B : ι → ℝ)
    (hf : ∀ i, Integrable (f i) ∧ |∫ x, f i x| ≤ B i) :
    Integrable (fun x => ∑ i, f i x) ∧
    |∫ x, ∑ i, f i x| ≤ ∑ i, B i := by
  constructor
  · exact integrable_finsetSum _ fun i _ => (hf i).1
  rw [integral_finsetSum _ (f := f) (fun i _ => (hf i).1)]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => (hf i).2)

theorem r_aggregate {ι : Type} [Fintype ι] {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {η : ℕ → ℝ} (hη : Tendsto η atTop (𝓝 0))
    {M L C : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ L)
    {μ : ∀ n, Cell d (N n) → ℝ} (hμ : ∀ n, ∑ t, μ n t ≤ C)
    (f : ∀ n, Cell d (N n) → ι → Scalar d)
    (hf : ∀ n t j, Integrable (f n t j) ∧
      |∫ x, f n t j x| ≤ (M / (wh (N n))^2 + L * |η n|) * μ n t) :
    Tendsto (fun n => ∫ x, ∑ t, ∑ j, f n t j x) atTop (𝓝 0) := by
  have hscale : Tendsto (fun n => wh (N n)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp hN
  have hdiv : Tendsto (fun n => M / (wh (N n))^2) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, Pi.inv_apply, inv_pow, zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero]
      using (hscale.inv_tendsto_atTop.pow 2).const_mul M
  have hcost : Tendsto (fun n => M / (wh (N n))^2 + L * |η n|) atTop (𝓝 0) := by
    simpa using hdiv.add (hη.abs.const_mul L)
  have ht : Tendsto (fun n => (Fintype.card ι : ℝ) * (M / (wh (N n))^2 + L * |η n|) * C)
      atTop (𝓝 0) := by
    simpa using (hcost.const_mul (Fintype.card ι : ℝ)).mul_const C
  refine squeeze_zero_norm (fun n => ?_) ht
  rw [Real.norm_eq_abs]
  have hinner (t : Cell d (N n)) :
      Integrable (fun x => ∑ j, f n t j x) ∧
      |∫ x, ∑ j, f n t j x| ≤
        (Fintype.card ι : ℝ) * (M / (wh (N n))^2 + L * |η n|) * μ n t := by
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc] using
      r_sum_int (f n t) (fun _ => (M / (wh (N n))^2 + L * |η n|) * μ n t) (hf n t)
  have houter := (r_sum_int (fun t x => ∑ j, f n t j x)
    (fun t => (Fintype.card ι : ℝ) * (M / (wh (N n))^2 + L * |η n|) * μ n t) hinner).2
  refine houter.trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hμ n) (by positivity)

end HTPair
