import Family.SBase

/-! Bounds for the joint angular and radial average. -/
noncomputable section
namespace HTFamily

variable {α β : Type} [Fintype α] [Fintype β]

private lemma s_abs_avg (g h : α → ℝ) (e : ∀ i, |g i| ≤ h i) : |avg g| ≤ avg h := by
  unfold avg
  rw [abs_div, abs_of_nonneg (Nat.cast_nonneg (Fintype.card α) : (0:ℝ) ≤ _)]
  exact div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => e i)) (Nat.cast_nonneg _)

theorem s_cos_bound [Nonempty β] (ρ : β → ℝ) (x : ℝ) :
    |avg (fun i => Real.cos (ρ i * x))| ≤ 1 := by
  apply (s_abs_avg _ (fun _ => 1) (fun i => Real.abs_cos_le_one _)).trans
  have h : (Fintype.card β : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [avg,h]

private lemma s_rect (f : α → β → ℝ) (g : α → ℝ) :
    avg (fun p : α × β => f p.1 p.2 * g p.1) = avg (fun i => avg (f i) * g i) := by
  unfold avg
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
  simp_rw [← Finset.sum_mul, div_mul_eq_mul_div]
  rw [← Finset.sum_div]
  ring


theorem s_combine [Nonempty α] {ε B c : ℝ} (hB : 1 ≤ B)
    (hc : |c| ≤ 1) (g w : α → ℝ) (f : α → β → ℝ)
    (hg : ∀ i, |g i| ≤ B) (havg : |avg g| ≤ ε) (hw : avg w ≤ 2 * ε)
    (hd : ∀ i, |avg (f i) - c| ≤ ε + 2 * w i) :
    |avg (fun p : α × β => f p.1 p.2 * g p.1)| ≤ 6 * B * ε := by
  let v (i : α) := (avg (f i) - c) * g i
  have h1 : avg (fun i => avg (f i) * g i) = avg v + c * avg g := by
    simp only [avg,v,sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum]
    ring
  have hn : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h2 : avg (fun i => (ε + 2 * w i)*B) = (ε + 2 * avg w) * B := by
    simp only [avg, ← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  have hv : |avg v| ≤ 5 * B * ε := by
    have hp (i : α) : |v i| ≤ (ε + 2*w i)*B := by
      dsimp only [v]
      rw [abs_mul]
      exact mul_le_mul (hd i) (hg i) (abs_nonneg _) ((abs_nonneg _).trans (hd i))
    refine (s_abs_avg v _ hp).trans ?_
    rw [h2]
    linarith only [mul_le_mul_of_nonneg_right hw (zero_le_one.trans hB)]
  have hh : |c * avg g| ≤ B * ε := by
    rw [abs_mul]
    exact mul_le_mul (hc.trans hB) havg (abs_nonneg _) (zero_le_one.trans hB)
  rw [s_rect f g, h1]
  exact (abs_add_le _ _).trans ((add_le_add hv hh).trans (le_of_eq (by ring)))

end HTFamily
