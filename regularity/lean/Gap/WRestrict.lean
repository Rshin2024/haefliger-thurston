import Gap.WChange
import Gap.WLocal
import Gap.WV
import Gap.WAct
import Gap.WHilbert

/-! # The product estimate controls all but a finite-dimensional subspace -/
noncomputable section
namespace Gap.W.Family
open MeasureTheory Critical.Spectral

variable {n r : ℕ} {δ e b : ℝ} {S : ScalarData δ e} (G : Family S n r b)

lemma restricted (hδ : δ ≤ 1/16) (hb : 0 < b) (hb' : b ≤ 1/32)
    (hsize : ((2:ℝ)^n-1)*e^2 ≤ b^2) (hprod : ProductBounds S n) :
    RestrictedGap G.localized b := by
  apply restricted_of_cont _ hb (fun l : Fin n → S.J => witness (vv_mem S l))
  intro z f hf hfc hz
  let F : X n → ℝ := f ∘ coords n
  have hF : Continuous F := hf.comp (coords n).continuous
  have hFC : HasCompactSupport F := hfc.comp_homeomorph (coords n)
  have ht := (trf_cont S hF).memLp_of_hasCompactSupport (μ := volume)
    (p := 2) (trf_compact S F)
  have hl : ‖G.localized z‖^2 ≤ ∫ y, (trf S n F y)^2 :=
    norm_bound_coordinates _ ht (G.localized_bound hδ hb' z f hz)
  apply (hl.trans (hprod.gap F hF hFC)).trans
  apply add_le_add
  · change ((2:ℝ)^n-1)*e^2 * (∫ y, (f (coords n y))^2) ≤ _
    rw [← norm_coordinates z f hz]
    exact mul_le_mul_of_nonneg_right hsize (sq_nonneg _)
  · refine le_of_eq (Finset.sum_congr rfl ?_)
    intro l _
    exact congrArg (· ^ 2) (inner_witness (vv_mem S l) z f hz).symm

end Gap.W.Family
