import Family.SBase

namespace HTFamily

open Metric

/-- A radial comparison away from a thin equatorial band, with a cap error inside it. -/
theorem s_point {d : ℕ} [NeZero d] {τ ε : ℝ} (ht : 0 < τ) (he : 0 < ε)
    {z : E d} (hz : ‖z‖ ≤ 1) (f : ℝ → ℝ) (hb : ∀ x, |f x| ≤ 1)
    (hf : ∀ x y : ℝ, |x| ≤ y → y ≤ 1 → τ*y ≤ |x| → |f x - f y| ≤ ε) :
    ∃ w : SDir d, ∀ x : SDir d, |f (inner ℝ x.val z) - f ‖z‖| ≤ ε + 2 * sCap τ w x := by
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
    obtain ⟨h₁, h₂⟩ := abs_le.mp (hb (inner ℝ x.val z))
    obtain ⟨h₃, h₄⟩ := abs_le.mp (hb ‖z‖)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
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
    exact (hf _ _ hu hz hl).trans (le_add_of_nonneg_right (by positivity))

end HTFamily
