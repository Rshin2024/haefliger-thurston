import Gap.QRates

/-! # Choice of even powers and a geometric tail majorant -/
noncomputable section
namespace Gap.Q
open Filter
open scoped Topology

lemma tail : ∀ᶠ j : ℕ in atTop, ∀ J : ℕ, j ≤ J →
    (∑ i ∈ Finset.Ico j J, (q⁻¹)^i) ≤ (1:ℝ) := by
  have hp : 0 < q := zero_lt_one.trans q_gt
  have hq : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ q_gt
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hp.le) hq
  filter_upwards [h.eventually (ge_mem_nhds (sub_pos.mpr hq))] with j hj
  intro J hJ
  change (q⁻¹)^j ≤ 1 - q⁻¹ at hj
  rw [geom_sum_Ico hq.ne hJ, div_le_iff_of_neg (sub_neg.mpr hq)]
  linarith only [hj, pow_nonneg (inv_nonneg.mpr hp.le) J]

lemma payoff {D x a : ℝ} {j : ℕ} (hx : 1 ≤ x) (hD : 0 ≤ D) (hDx : D^j ≤ x)
    (ha : a ≤ 1/x^16) : D^j * a ≤ x⁻¹ := by
  have hx0 := zero_lt_one.trans_le hx
  calc
    _ ≤ D^j * (1 / x^16) := mul_le_mul_of_nonneg_left ha (pow_nonneg hD j)
    _ ≤ x * (1 / x^16) := mul_le_mul_of_nonneg_right hDx (by positivity)
    _ ≤ x * (1 / x^2) := mul_le_mul_of_nonneg_left
      (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hx (by decide))) hx0.le
    _ = _ := by field_simp

variable {I : Type} [Fintype I] [Nonempty I]
  {δ c D : ℝ} {M : I → Mat ℤ} {p : ℕ}

lemma dyadic_bound (ht : ∀ᶠ X in atTop, TraceBound X)
    (hl : Letters p M δ) (hδ : 0 < δ) (hδ' : δ ≤ 1/10)
    (hc : 0 < c) (hc' : c ≤ 1) (hk : c*(p:ℝ) ≤ Fintype.card I)
    (hD : 1 ≤ D) (hu : (4:ℝ)^801 ≤ p) (hv : (4/c^2)^801 ≤ (p:ℝ)) (hw : D^801 ≤ (p:ℝ)) :
    ∀ᶠ i : ℕ in atTop, ∃ k : ℕ, 0 < k ∧
      D^(2*k)*powerTrace p (2*k) M ((2:ℝ)^i) ≤ (q⁻¹)^i := by
  have hp : (1:ℝ) < p := by exact_mod_cast hl.prime.one_lt
  have hq := tendsto_pow_atTop_atTop_of_one_lt q_gt
  filter_upwards [hq.eventually ht, hq.eventually (eventually_ge_atTop ((p:ℝ)^2))] with i hi hxi
  have hX := one_le_pow₀ (n := i) q_gt.le
  have h0 := zero_le_one.trans hX
  obtain ⟨k,hk',hlo,hhi⟩ := even hp hxi
  have hA := power_le (by norm_num : (0:ℝ) ≤ 4) h0 hu hhi
  have hB := power_le (by positivity) h0 hv hhi
  have h0' := zero_le_one.trans hD
  have he : (2:ℝ)^i ≤ (q^i)^401 :=
    (scale i).symm.le.trans (pow_le_pow_right₀ hX (by decide))
  have hb : TraceBound (q^i) := hi
  refine ⟨k,hk',?_⟩
  rw [inv_pow]
  exact payoff hX h0' (power_le h0' h0 hw hhi)
    (hb hl hδ hδ' hc hc' hk (by omega) (scale i).le he hlo hhi hA hB)

end Gap.Q
