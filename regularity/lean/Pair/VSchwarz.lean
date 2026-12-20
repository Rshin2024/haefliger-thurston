import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

/-! A scalar Cauchy–Schwarz bound with the second square integral allowed to be infinite. -/
noncomputable section
namespace HTPair.V
open MeasureTheory Filter
open scoped ENNReal

theorem schwarz {Z : Type} [MeasurableSpace Z] {σ : Measure Z} [IsProbabilityMeasure σ]
    (D : Set Z) (hD : MeasurableSet D) (w v : Z → ℝ)
    (hw : Measurable w) (hws : Integrable (fun z => (w z)^2) σ)
    (hv : Measurable v) (hb : ∃ C : ℝ, ∀ z ∈ D, |v z| ≤ C)
    {L : ℝ} (hL : 0 < L) (hbound : (∫ z, (w z)^2 ∂σ) ≤ L) :
    ENNReal.ofReal ((∫ z in D, w z * v z ∂σ)^2) ≤
      ENNReal.ofReal L * ∫⁻ z, ENNReal.ofReal ((v z)^2) ∂σ := by
  obtain ⟨C, hc⟩ := hb
  have hvD : Integrable (fun z => (v z)^2) (σ.restrict D) := by
    refine (integrable_const (C^2)).mono' (hv.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hD] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hc z hz) 2
  have hwD : Integrable (fun z => (w z)^2) (σ.restrict D) := hws.integrableOn
  have hp : Integrable (fun z => w z * v z) (σ.restrict D) := by
    refine (hwD.add hvD).mono' (hw.mul hv).aestronglyMeasurable ?_
    refine Eventually.of_forall fun z => ?_
    change ‖w z * v z‖ ≤ (w z)^2 + (v z)^2
    rw [Real.norm_eq_abs, abs_mul]
    nlinarith [sq_abs (w z), sq_abs (v z), sq_nonneg (|w z| - |v z|)]
  let a := ∫ z in D, w z * v z ∂σ
  have he := integral_mono (hp.const_mul (2 * L * a))
    ((hwD.const_mul (a^2)).add (hvD.const_mul (L^2))) (fun z => by
      change 2 * L * a * (w z * v z) ≤ a^2 * (w z)^2 + L^2 * (v z)^2
      nlinarith only [sq_nonneg (a * w z - L * v z)])
  simp only [Pi.add_apply] at he
  rw [integral_add (hwD.const_mul (a^2)) (hvD.const_mul (L^2)), integral_const_mul,
    integral_const_mul, integral_const_mul] at he
  have hwL : (∫ z in D, (w z)^2 ∂σ) ≤ L :=
    (setIntegral_le_integral hws (Eventually.of_forall (fun _ => sq_nonneg _))).trans hbound
  have hsq : a^2 ≤ L * (∫ z in D, (v z)^2 ∂σ) := by
    apply (mul_le_mul_iff_right₀ hL).mp
    change 2 * L * a * a ≤ _ at he
    nlinarith only [he, mul_le_mul_of_nonneg_left hwL (sq_nonneg a)]
  refine (ENNReal.ofReal_le_ofReal hsq).trans ?_
  rw [ENNReal.ofReal_mul hL.le,
      ofReal_integral_eq_lintegral_ofReal hvD (Eventually.of_forall (fun _ => sq_nonneg _))]
  exact mul_le_mul_right (lintegral_mono' Measure.restrict_le_self le_rfl) _

end HTPair.V
