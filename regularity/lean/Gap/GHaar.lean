import Gap.GInterval

/-! # Translated Haar vectors in the real Hilbert space -/
noncomputable section
namespace Gap
open MeasureTheory Filter
open scoped InnerProductSpace

/-- The half-open convention makes the two halves disjoint for every N. -/
theorem haarℓ_ae (N u : ℝ) : ⇑(haarℓ N u) =ᵐ[volume] haar N u := by
  let v := u + 1 / (2*N)
  let w := u + 1 / N
  unfold haarℓ
  filter_upwards [Lp.coeFn_smul (Real.sqrt N) (indIco u v - indIco v w),
    Lp.coeFn_sub (indIco u v) (indIco v w), indIco_ae u v, indIco_ae v w]
    with x hs hd hl hr
  rw [hs,Pi.smul_apply,hd,Pi.sub_apply,hl,hr,smul_eq_mul]
  change _ = if u ≤ x ∧ x < v then Real.sqrt N else
    if v ≤ x ∧ x < w then -Real.sqrt N else 0
  by_cases h₁ : u ≤ x ∧ x < v
  · have h₂ : ¬ (v ≤ x ∧ x < w) := fun h => h₁.2.not_ge h.1
    simp [Set.indicator,h₁,h₂]
  · by_cases h₂ : v ≤ x ∧ x < w <;> simp [Set.indicator,h₁,h₂]

private theorem norm_halves {u v w : ℝ} (h₁ : u ≤ v) (h₂ : v ≤ w) :
    ‖indIco u v - indIco v w‖ ^ 2 = w - u := by
  rw [norm_sub_sq_real,← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,
    indIco_inner,indIco_inner,indIco_inner]
  simp only [min_self,max_self,min_eq_left h₂,max_eq_right h₁,sub_self,
    max_eq_left (sub_nonneg.mpr h₁),max_eq_left (sub_nonneg.mpr h₂)]
  ring

theorem haarℓ_norm {N : ℝ} (hN : 0 < N) (u : ℝ) : ‖haarℓ N u‖ = 1 := by
  have hu : u ≤ u + 1/(2*N) := le_add_of_nonneg_right (by positivity)
  have hv : u + 1/(2*N) ≤ u + 1/N :=
    add_le_add_right (one_div_le_one_div_of_le hN (by linarith)) _
  have hsq : ‖haarℓ N u‖ ^ 2 = 1 := by
    rw [haarℓ,norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _),
      mul_pow,Real.sq_sqrt hN.le,norm_halves hu hv,add_sub_cancel_left]
    exact mul_one_div_cancel hN.ne'
  exact (sq_eq_one_iff.mp hsq).resolve_right
    (ne_of_gt ((neg_lt_zero.mpr zero_lt_one).trans_le (norm_nonneg _)))

theorem haarℓ_continuous (N : ℝ) : Continuous (haarℓ N) := by
  have hl : Continuous (fun u => indIco u (u+1/(2*N))) := by
    simpa only [add_zero] using indIco_continuous 0 (1/(2*N))
  exact (continuous_const (y := Real.sqrt N)).smul
    (hl.sub (indIco_continuous (1/(2*N)) (1/N)))

end Gap
