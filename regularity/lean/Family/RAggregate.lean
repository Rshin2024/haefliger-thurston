import Family.WBase

/-! Summing cellwise curl errors, with a fixed number of tensor components
and a variable number of cells of bounded total support volume. -/
noncomputable section
namespace HTFamily
open MeasureTheory Filter
open scoped Topology

variable {d : ℕ}

theorem r_freq_cost {u ρ M L C : ℝ} (hu : 1 ≤ u) (hρ : u^10 ≤ ρ)
    (hM : 0 ≤ M) (hL : 0 ≤ L) (hC : 0 ≤ C) :
    (2*M*L*C + 2*M*L*(C*u^8))/ρ ≤ 4*M*L*C/u^2 := by
  have hp : 0 < u := zero_lt_one.trans_le hu
  have ht : 0 < u^10 := by positivity
  refine (div_le_div_of_nonneg_left (by positivity) ht hρ).trans ?_
  rw [div_le_div_iff₀ ht (by positivity : 0 < u^2)]
  have h1 : 1 ≤ u^8 := one_le_pow₀ hu
  have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2*M*L*C*u^2 by positivity)
  linarith only [h2]

private theorem r_sum_int {ι : Type} [Fintype ι] (f : ι → Scalar d) (B : ι → ℝ)
    (hf : ∀ i, Integrable (f i) ∧ |∫ x, f i x| ≤ B i) :
    Integrable (fun x => ∑ i, f i x) ∧
    |∫ x, ∑ i, f i x| ≤ ∑ i, B i := by
  constructor
  · exact integrable_finsetSum _ fun i _ => (hf i).1
  rw [integral_finsetSum _ (f := f) (fun i _ => (hf i).1)]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => (hf i).2)

theorem r_aggregate {ι : Type} [Fintype ι] {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {M C : ℝ} (hM : 0 ≤ M)
    {μ : ∀ n, Cell d (N n) → ℝ} (hμ : ∀ n, ∑ t, μ n t ≤ C)
    (f : ∀ n, Cell d (N n) → ι → Scalar d)
    (hf : ∀ n t j, Integrable (f n t j) ∧
        |∫ x, f n t j x| ≤ M / (wh (N n))^2 * μ n t) :
    Tendsto (fun n => ∫ x, ∑ t, ∑ j, f n t j x) atTop (𝓝 0) := by
  have hscale : Tendsto (fun n => wh (N n)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp hN
  have hdiv : Tendsto (fun n => M / (wh (N n))^2) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, Pi.inv_apply, inv_pow, zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero]
      using (hscale.inv_tendsto_atTop.pow 2).const_mul M
  have ht : Tendsto (fun n => (Fintype.card ι : ℝ) * (M / (wh (N n))^2) * C)
      atTop (𝓝 0) := by
    simpa using (hdiv.const_mul (Fintype.card ι : ℝ)).mul_const C
  refine squeeze_zero_norm (fun n => ?_) ht
  rw [Real.norm_eq_abs]
  have hinner (t : Cell d (N n)) :
      Integrable (fun x => ∑ j, f n t j x) ∧
      |∫ x, ∑ j, f n t j x| ≤
        (Fintype.card ι : ℝ) * (M / (wh (N n))^2) * μ n t := by
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc] using
      r_sum_int (f n t) (fun _ => M / (wh (N n))^2 * μ n t) (hf n t)
  have houter := (r_sum_int (fun t x => ∑ j, f n t j x)
    (fun t => (Fintype.card ι : ℝ) * (M / (wh (N n))^2) * μ n t) hinner).2
  refine houter.trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hμ n) (by positivity)

end HTFamily
