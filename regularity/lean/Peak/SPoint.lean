import Peak.SBase

namespace Peak
open Metric

/-- A radial upper bound away from the equator gives a pointwise bound with a cap error. -/
theorem s_point {d : Shape} {τ ε : ℝ} (ht : 0 < τ) (he : 0 < ε)
    (z : E d) (f : ℝ → ℝ) (hb : ∀ x, f x ≤ 1)
    (hf : ∀ x : ℝ, |x| ≤ ‖z‖ → τ * ‖z‖ ≤ |x| → f x ≤ ε) :
    ∃ w : SDir d, ∀ x : SDir d, f (inner ℝ x.val z) ≤ ε + sCap τ w x := by
  obtain ⟨w, hw⟩ : ∃ w : SDir d, ‖z‖ • w.val = z := by
    by_cases h : z = 0
    · refine ⟨⟨basis (0 : I d), mem_sphere_zero_iff_norm.mpr ?_⟩, by simp [h]⟩
      simp [basis]
    · have hn := norm_ne_zero_iff.mpr h
      refine ⟨⟨‖z‖⁻¹ • z, mem_sphere_zero_iff_norm.mpr ?_⟩, ?_⟩
      · simp [norm_smul, hn]
      · exact smul_inv_smul₀ hn z
  refine ⟨w, fun x => ?_⟩
  by_cases h : |inner ℝ x.val w.val| ≤ τ
  · have hs : sCap τ w x = 1 := by
      have hd := (div_le_one ht).mpr h
      unfold sCap
      rw [min_eq_left (by linarith), max_eq_right zero_le_one]
    rw [hs]
    exact (hb _).trans (le_add_of_nonneg_left he.le)
  · have hl : τ * ‖z‖ ≤ |inner ℝ x.val z| := by
      calc
        τ * ‖z‖ = ‖z‖ * τ := mul_comm _ _
        _ ≤ ‖z‖ * |inner ℝ x.val w.val| :=
          mul_le_mul_of_nonneg_left (le_of_not_ge h) (norm_nonneg _)
        _ = |inner ℝ x.val (‖z‖ • w.val)| := by
          rw [real_inner_smul_right, abs_mul, abs_of_nonneg (norm_nonneg z)]
        _ = |inner ℝ x.val z| := by rw [hw]
    have hu : |inner ℝ x.val z| ≤ ‖z‖ := by
      simpa only [sDir_unit, one_mul] using abs_real_inner_le_norm x.val z
    have hcap : 0 ≤ sCap τ w x := le_max_left _ _
    exact (hf _ hu hl).trans (le_add_of_nonneg_right hcap)

end Peak
