import Gap.WRestrict
import Gap.WCut
import Gap.WProduct

/-! # From the scalar finite-test criterion to the local average in every dimension -/
noncomputable section
namespace Gap
open MeasureTheory Critical.Spectral W

private lemma scalar_budget (n : ℕ) {b : ℝ} (hb : 0 < b) :
    ∃ e : ℝ, 0 < e ∧ ((2:ℝ)^n-1) * e^2 ≤ b^2 := by
  have h : 1 ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
  have hpos := zero_lt_one.trans_le h
  refine ⟨b/2^n,div_pos hb hpos,?_⟩
  have hle : (2:ℝ)^n-1 ≤ ((2:ℝ)^n)^2 := by
    nlinarith only [h,sq_nonneg ((2:ℝ)^n-1)]
  exact (mul_le_mul_of_nonneg_right hle (sq_nonneg _)).trans_eq
    (by rw [← mul_pow,mul_div_cancel₀ _ hpos.ne'])

/-- The same near-identity distribution supplies an operator of norm at
most b and a finite-rank remainder on the supported inputs. -/
theorem local_average (h : ScalarCriterion) (n r : ℕ) (hn : 0 < n) :
    ∀ b : ℝ, 0 < b → b ≤ 1/32 →
      ∃ (p : Distribution (E n ≃ₜ E n)) (hg : ∀ i, Good r b (p.actor i))
        (R K : Hn n →L[ℝ] Hn n),
        LocalAverage volume p hg R K ∧ ‖R‖ ≤ b ∧ HasFiniteRank K := by
  intro b hb hb'
  obtain ⟨e,he,hsize⟩ := scalar_budget n hb
  obtain ⟨δ,hδ,hcut⟩ := cutoff n r hb
  obtain ⟨S⟩ := h (min δ (1/16)) e (lt_min hδ (by norm_num)) he
  have hnear (i : S.I) : (S.A i).Near δ := by
    obtain ⟨h1,h2,h3,h4⟩ := S.near i
    exact ⟨h1.trans (min_le_left ..),h2.trans (min_le_left ..),
      h3.trans (min_le_left ..),h4.trans (min_le_left ..)⟩
  choose g hg ha using fun i : Fin n → S.I =>
    hcut (fun j => S.A (i j)) (fun j => hnear (i j))
  let G : Family S n r b := ⟨g,hg,ha⟩
  have hs := scalar_bounds S (min_le_right ..)
  have hp := G.restricted (min_le_right ..) hb hb' hsize (product_bounds S hs n hn)
  obtain ⟨R,hR,hK⟩ := hp.split hb.le
  refine ⟨G.distn,fun i => G.good i,R,G.localized-R,?_,hR,hK⟩
  intro z hz
  rw [sub_apply, add_sub_cancel, G.localized_eq hb' z hz]
  simp only [Family.op, sum_apply, smul_apply]
  rfl

end Gap
