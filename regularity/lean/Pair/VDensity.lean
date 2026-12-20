import Pair.QDefs
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-! Integrability of the reciprocal squared channel density in the strict dimension range. -/
noncomputable section
namespace HTPair
open MeasureTheory Filter

private theorem density_compare (d : Shape) (ξ : E d) :
    (1 + ‖ξ‖)^(2*d.d) ≤ (2 : ℝ)^(2*d.d) * (density d ξ)^2 := by
  have h : (1 + ‖ξ‖)^d.d ≤ (2 : ℝ)^d.d * density d ξ := by
    unfold density
    rcases le_total ‖ξ‖ 1 with hu | hu
    · calc
        _ ≤ (2 : ℝ)^d.d := pow_le_pow_left₀ (by positivity) (by linarith) _
        _ ≤ _ := le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))
    · calc
        _ ≤ (2 * ‖ξ‖)^d.d := pow_le_pow_left₀ (by positivity) (by linarith) _
        _ = 2^d.d * ‖ξ‖^d.d := mul_pow _ _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)
  rw [mul_comm 2 d.d, pow_mul, pow_mul]
  simpa only [mul_pow] using pow_le_pow_left₀ (by positivity) h 2

theorem density_inv_int (d : Shape) :
    Integrable (fun ξ : E d => ((density d ξ)^2)⁻¹) (scaled d) := by
  have hd : (Module.finrank ℝ (E d) : ℝ) < ((2*d.d : ℕ) : ℝ) := by
    rw [finrank_euclideanSpace_fin]
    exact_mod_cast d.low
  unfold scaled
  apply Integrable.smul_measure _ (ENNReal.inv_ne_top.mpr (mass_pos d).ne')
  refine ((integrable_one_add_norm (μ := volume) hd).const_mul
    ((2 : ℝ)^(2*d.d))).mono' ?_ (Eventually.of_forall fun ξ => ?_)
  · unfold density
    fun_prop
  have hpos : 0 < density d ξ := by unfold density; positivity
  rw [Real.norm_eq_abs, abs_of_pos (by positivity), Real.rpow_neg (by positivity),
      Real.rpow_natCast, ← div_eq_mul_inv, ← one_div]
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact density_compare d ξ

end HTPair
