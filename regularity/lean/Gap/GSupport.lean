import Gap.GHaar
import Mathlib.Tactic.Linarith

/-! # Support of translated interval means and Haar coefficients -/
noncomputable section
namespace Gap
open MeasureTheory
open scoped InnerProductSpace

private lemma window_outside {N u t : ℝ} (hN : 1 ≤ N) (hu : u ∉ Set.Icc (-4) 3)
    (ht : t ∈ Set.Ico u (u + 1/N)) : 3 < |t| := by
  have hlen : 1/N ≤ 1 := (div_le_iff₀ (by linarith : 0 < N)).mpr (by simpa using hN)
  by_contra hn
  have hb := abs_le.mp (le_of_not_gt hn)
  exact hu ⟨by linarith [hb.1,ht.2],by linarith [hb.2,ht.1]⟩

/-- A window of length at most one meeting the support must start in [-4,3]. -/
theorem mean_zero {N : ℝ} (hN : 1 ≤ N) (x : H) (hx : ∀ᵐ t : ℝ, 3 < |t| → x t = 0)
    {u : ℝ} (hu : u ∉ Set.Icc (-4) 3) : mean N x u = 0 := by
  unfold mean
  apply mul_eq_zero_of_right
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_of_ae hx,ae_restrict_mem measurableSet_Ico] with t ht hw
  exact ht (window_outside hN hu hw)

private lemma haar_off_window {N u t : ℝ} (hN : 1 ≤ N)
    (ht : t ∉ Set.Ico u (u + 1/N)) : haar N u t = 0 := by
  have hpos : 0 < N := by linarith
  have h₀ : 0 ≤ 1/(2*N) := div_nonneg zero_le_one (by linarith)
  have h₁ : 1/(2*N) ≤ 1/N := one_div_le_one_div_of_le hpos (by linarith)
  unfold haar
  split
  · rename_i h
    exact (ht ⟨h.1, by linarith [h.2]⟩).elim
  split
  · rename_i h
    exact (ht ⟨by linarith [h.1], h.2⟩).elim
  rfl

/-- The cutoff equals one wherever a supported input can have a nonzero coefficient. -/
theorem cut_haarℓ {N : ℝ} (hN : 1 ≤ N) (x : H) (hx : ∀ᵐ t : ℝ, 3 < |t| → x t = 0)
    (u : ℝ) : cut u * ⟪x,haarℓ N u⟫_ℝ = ⟪x,haarℓ N u⟫_ℝ := by
  by_cases hu : u ∈ Set.Icc (-4) 3
  · have hb : |u| ≤ 4 := abs_le.mpr ⟨hu.1,by linarith [hu.2]⟩
    rw [cut,min_eq_left (by linarith : 1 ≤ 5 - |u|),max_eq_right zero_le_one,one_mul]
  have hz : ⟪x,haarℓ N u⟫_ℝ = 0 := by
    rw [L2.inner_def]
    apply integral_eq_zero_of_ae
    filter_upwards [hx,haarℓ_ae N u] with t ht ha
    by_cases hw : t ∈ Set.Ico u (u + 1/N)
    · simp [ht (window_outside hN hu hw)]
    · simp [ha,haar_off_window hN hw]
  rw [hz,mul_zero]

end Gap
