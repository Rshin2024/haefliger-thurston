import Gap.WActorDef

/-! The inverse half-density average on representatives, and the product of the
coordinate coefficients on the output ball. -/

noncomputable section
namespace Gap.W.Family
open Critical.Spectral MeasureTheory Filter

variable {n r : ℕ} {δ e b : ℝ} {S : ScalarData δ e} (G : Family S n r b)

/-- Choose a common full-measure set for the entire finite family. -/
lemma op_ae (z : Hn n) (f : E n → ℝ) (hz : (z : E n → ℝ) =ᵐ[volume] f) :
    ∀ᵐ x : E n, G.op z x = ∑ i : Fin n → S.I, (Fintype.card (Fin n → S.I) : ℝ)⁻¹ *
      (invHalfJac (G.g i) x * f ((G.g i).symm x)) := by
  let c : ℝ := (Fintype.card (Fin n → S.I) : ℝ)⁻¹
  let F := fun i : Fin n → S.I =>
    halfDensity volume (G.g i) (G.good i).forward_one (G.good i).inverse_one z
  have hop : G.op z = ∑ i, c • F i := by
    simp only [op, sum_apply, smul_apply, c, F]
  have he (i : Fin n → S.I) :
      ∀ᵐ x : E n, (c • F i : Hn n) x = c * (invHalfJac (G.g i) x * f ((G.g i).symm x)) := by
    have hf : (F i : E n → ℝ) =ᵐ[volume]
        fun x => invHalfJac (G.g i) x * f ((G.g i).symm x) :=
      halfDensity_spec volume (G.g i) (G.good i).forward_one (G.good i).inverse_one hz
    filter_upwards [Lp.coeFn_smul c (F i), hf] with x hs hx
    rw [hs, Pi.smul_apply, smul_eq_mul, hx]
  rw [hop]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i => c • F i),
    ae_all_iff.mpr he] with x hx ha
  exact hx.trans (Finset.sum_congr rfl fun i _ => ha i)

private lemma coord_abs {x : E n} (hx : ‖x‖ ≤ 5/2) (j : Fin n) : |x j| ≤ 5/2 := by
  rw [← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le x j).trans hx

include G in
/-- On the output ball, both the input and output cutoffs are identically one. -/
lemma coeff_prod (hb : b ≤ 1/32) (ht : ∀ {x : ℝ}, |x| ≤ 5/2 → θ x = 1)
    (i : Fin n → S.I) (x : E n) (hx : ‖x‖ ≤ 9/4) :
    (∏ j, cf S (i j) (x j)) =
      (Fintype.card (Fin n → S.I) : ℝ)⁻¹ *
        ∏ j, |safeDen ((S.A (i j)).den (x j))|⁻¹ := by
  have he := G.agree i x (hx.trans (by norm_num))
  have hy : ‖(G.g i).symm x‖ ≤ 5/2 := by
    exact (norm_le_norm_sub_add _ x).trans (by linarith only [hx,hb,(G.good i).inverse_moves x])
  have h1 (j : Fin n) : θ (x j) = 1 := ht (coord_abs (hx.trans (by norm_num)) j)
  have h2 (j : Fin n) : θ (raw (S.A (i j)) (x j)) = 1 := by
    rw [he] at hy
    exact ht (coord_abs hy j)
  simp only [cf, wt, h1, h2, one_mul, mul_one, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, inv_pow]

end Gap.W.Family
