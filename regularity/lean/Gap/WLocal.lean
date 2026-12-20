import Gap.WLink
import Gap.WHilbertOuter

/-! # Removing the output cutoff on local inputs -/
noncomputable section
namespace Gap.W.Family
open MeasureTheory Metric Critical.Spectral

variable {n r : ℕ} {δ e b : ℝ} {S : ScalarData δ e} (G : Family S n r b)

def localized : Hn n →L[ℝ] Hn n := (outer n).comp G.op

theorem localized_eq (hb : b ≤ 1/32) (z : Hn n) (hz : LocalInput z) :
    G.localized z = G.op z := by
  apply Lp.ext
  have hzero (i : Fin n → S.I) :
      ∀ᵐ x : E n, x ∉ closedBall (0 : E n) (9/4) → z ((G.g i).symm x) = 0 := by
    filter_upwards [pull_ae volume _ (G.good i).forward_one hz] with x hx
    intro h
    apply hx
    intro hi
    have hy := mem_closedBall_zero_iff.mp hi
    refine h (mem_closedBall_zero_iff.mpr ?_)
    have h1 := (G.good i).inverse_moves x
    rw [norm_sub_rev] at h1
    exact (norm_le_norm_sub_add x ((G.g i).symm x)).trans (by linarith only [h1,hy,hb])
  change (outer n (G.op z) : E n → ℝ) =ᵐ[volume] _
  filter_upwards [outer_ae (G.op z), G.op_ae z z Filter.EventuallyEq.rfl,
    ae_all_iff.mpr hzero] with x ho hv h
  rw [ho]
  by_cases hx : x ∈ closedBall (0 : E n) (9/4)
  · exact Set.indicator_of_mem hx _
  · rw [Set.indicator_of_notMem hx,hv]
    simp only [fun i => h i hx,mul_zero,Finset.sum_const_zero]

theorem localized_bound (hδ : δ ≤ 1/16) (hb : b ≤ 1/32)
    (z : Hn n) (f : E n → ℝ) (hz : (z : E n → ℝ) =ᵐ[volume] f) :
    ∀ᵐ y : E n, |G.localized z y| ≤
      |trf S n (fun x => f (WithLp.toLp 2 x)) (WithLp.ofLp y)| := by
  filter_upwards [outer_ae (G.op z), G.link hδ hb z f hz] with y ho hl
  change |outer n (G.op z) y| ≤ _
  rw [ho]
  by_cases h : y ∈ closedBall (0 : E n) (9/4)
  · rw [Set.indicator_of_mem h,hl (mem_closedBall_zero_iff.mp h)]
  · rw [Set.indicator_of_notMem h,abs_zero]
    exact abs_nonneg _

end Gap.W.Family
