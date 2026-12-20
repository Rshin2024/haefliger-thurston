import Pair.VPoint
import Pair.VDensity
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Uniform second moment of the covector multiplier -/
noncomputable section
namespace HTPair.Dynamics
open MeasureTheory Filter
open scoped ENNReal

variable {d : Shape} {G : Type} [Group G] (P : Dynamics d G)

private theorem positive (ξ : E d) : 0 < density d ξ := by
  unfold density
  positivity

private def cost (ξ : E d) : ℝ := ((density d ξ)^2)⁻¹

private theorem cost_cont (d : Shape) : Continuous (cost (d := d)) := by
  refine ((show Continuous (density d) by unfold density; fun_prop).pow 2).inv₀ ?_
  exact fun ξ => (sq_pos_of_pos (positive ξ)).ne'

theorem weight_continuous (a : G) (y : P.Y) (hc : Continuous (P.cov a y)) :
    Continuous (P.weight a y) := by
  have hp : 0 < P.J a y := P.A_pos a y
  have hφ : Continuous (density d) := by unfold density; fun_prop
  change Continuous (fun q : Freq d =>
    density d q.val / (Real.sqrt (P.J a y) * density d (P.cov a y q.val)))
  refine Continuous.div (hφ.comp continuous_subtype_val) ?_
    (fun q => (mul_pos (Real.sqrt_pos.mpr hp) (positive (P.cov a y q.val))).ne')
  exact (continuous_const (y := Real.sqrt (P.J a y))).mul
    (hφ.comp (hc.comp continuous_subtype_val))

theorem weight_square_integrable (a : G) (y : P.Y) (hc : Continuous (P.cov a y)) :
    Integrable (fun q => (P.weight a y q)^2) (law d) :=
  ((P.weight_continuous a y hc).pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private theorem majorant (a : G) (y : P.Y) (q : Freq d) :
    P.weight a y q ^ 2 ≤
      ((1 + (2 : ℝ)^d.d)^2 / P.J a y) * cost (P.cov a y q.val) := by
  have hj : 0 < P.J a y := P.A_pos a y
  have he : density d q.val ≤ 1 + (2 : ℝ)^d.d :=
    add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) (norm_freq q).2 _) _
  change (density d q.val / (Real.sqrt (P.J a y) * density d (P.cov a y q.val)))^2 ≤ _
  rw [div_pow, mul_pow, Real.sq_sqrt hj.le, div_mul_eq_div_div, cost, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (positive q.val).le he 2) hj.le)
    (sq_nonneg _)

private theorem pushed_bound (a : G) (y : P.Y) (hc : Continuous (P.cov a y))
    (hm : Measure.map (P.cov a y) (scaled d) = ENNReal.ofReal (P.J a y) • scaled d) :
    Integrable (fun q : Freq d => cost (P.cov a y q.val)) (law d) ∧
    (∫ q, cost (P.cov a y q.val) ∂law d) ≤
      P.J a y * ∫ ξ, cost ξ ∂scaled d := by
  let F := P.cov a y ∘ (Subtype.val : Freq d → E d)
  have hF : Measurable F := hc.measurable.comp measurable_subtype_coe
  have h : (law d).map F ≤ ENNReal.ofReal (P.J a y) • scaled d := by
    unfold F
    rw [← Measure.map_map hc.measurable measurable_subtype_coe, law_map_scaled, ← hm]
    exact Measure.map_mono Measure.restrict_le_self hc.measurable
  have hi : Integrable cost (ENNReal.ofReal (P.J a y) • scaled d) :=
    (density_inv_int d).smul_measure ENNReal.ofReal_ne_top
  refine ⟨(hi.mono_measure h).comp_measurable hF, ?_⟩
  have hnonneg (x : E d) : 0 ≤ cost x := inv_nonneg.mpr (sq_nonneg _)
  have ho := integral_mono_measure h (Eventually.of_forall hnonneg) hi
  have hj : 0 ≤ P.J a y := (P.A_pos a y).le
  rw [integral_smul_measure, ENNReal.toReal_ofReal hj, smul_eq_mul,
    integral_map hF.aemeasurable (cost_cont d).aestronglyMeasurable] at ho
  exact ho

/-- The angular Jacobian cancels after changing the covector variable. -/
theorem weight_bound (hc : ∀ a y, Continuous (P.cov a y))
    (hm : ∀ a y, Measure.map (P.cov a y) (scaled d) =
      ENNReal.ofReal (P.J a y) • scaled d) :
    ∃ L : ℝ, 0 < L ∧ ∀ a y, (∫ q, P.weight a y q ^ 2 ∂law d) ≤ L := by
  let a₀ := (1 + (2 : ℝ)^d.d)^2
  let C := ∫ x, cost x ∂scaled d
  refine ⟨max 1 (a₀*C), zero_lt_one.trans_le (le_max_left ..), ?_⟩
  intro a y
  obtain ⟨hi, hle⟩ := P.pushed_bound a y (hc a y) (hm a y)
  have hj : 0 < P.J a y := P.A_pos a y
  have ha : 0 ≤ a₀ / P.J a y := div_nonneg (sq_nonneg _) hj.le
  refine le_trans ?_ (le_max_right 1 (a₀*C))
  calc
    _ ≤ ∫ q, a₀ / P.J a y * cost (P.cov a y q.val) ∂law d :=
      integral_mono (P.weight_square_integrable a y (hc a y)) (hi.const_mul _)
        (P.majorant a y)
    _ ≤ a₀ / P.J a y * (P.J a y * C) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hle ha
    _ = a₀ * C := by rw [← mul_assoc, div_mul_cancel₀ _ hj.ne']

end HTPair.Dynamics
