import Orbit.ARieszDefs
import Mathlib.MeasureTheory.Function.L2Space

/-! A single integrable envelope for all finite sums of squared coefficients. -/
noncomputable section
namespace HTOrbit
open MeasureTheory Filter
open scoped ENNReal

theorem A_envelope {G Y : Type} [Countable G] [MeasurableSpace Y] {μ : Measure Y}
    {V : G → Y → ℝ} {B : ℝ} (hv : ∀ a, MemLp (V a) 2 μ) (hb : 0 ≤ B)
    (h : ∀ S : Finset G, (∑ a ∈ S, ∫ y, (V a y)^2 ∂μ) ≤ B) :
    ∃ w : Y → ℝ, Integrable w μ ∧
      ∀ᵐ y ∂μ, ∀ S : Finset G, (∑ a ∈ S, (V a y)^2) ≤ w y := by
  let u : G → Y → ℝ≥0∞ := fun a y => ENNReal.ofReal ((V a y)^2)
  let W : Y → ℝ≥0∞ := fun y => ∑' a, u a y
  have hm (a : G) : AEMeasurable (u a) μ :=
    (hv a).integrable_sq.aemeasurable.ennreal_ofReal
  have hW : AEMeasurable W μ := by
    simp only [W, ENNReal.tsum_eq_iSup_sum]
    exact .iSup fun S => Finset.aemeasurable_fun_sum S fun a _ => hm a
  have hu (a : G) : (∫⁻ y, u a y ∂μ) = ENNReal.ofReal (∫ y, (V a y)^2 ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal (hv a).integrable_sq
      (Eventually.of_forall fun _ => sq_nonneg _)).symm
  have hbound : (∫⁻ y, W y ∂μ) ≤ ENNReal.ofReal B := by
    unfold W
    rw [lintegral_tsum hm, ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun S => ?_
    simp_rw [hu]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => integral_nonneg (fun y => sq_nonneg (V a y)))]
    apply (ENNReal.ofReal_le_iff_le_toReal ENNReal.ofReal_ne_top).mpr
    rw [ENNReal.toReal_ofReal hb]
    exact h S
  have hfin := (hbound.trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨fun y => (W y).toReal, integrable_toReal_of_lintegral_ne_top hW hfin, ?_⟩
  filter_upwards [ae_lt_top' hW hfin] with y hy
  intro S
  apply (ENNReal.ofReal_le_iff_le_toReal hy.ne).mp
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  exact ENNReal.sum_le_tsum (f := fun a => u a y) S

end HTOrbit
