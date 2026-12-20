import Orbit.RBase
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Pushforward density and integrals along the limiting transformations. -/

noncomputable section
namespace HTOrbit.R
open MeasureTheory
open scoped ENNReal

section Density
variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} {T S : Y → Y} {J : Y → ℝ}

private theorem map_of_inverse_change (hT : Measurable T) (hJ : Measurable J)
    (hinv : ∀ z, T (S z) = z)
    (hc : ∀ F : Y → ℝ≥0∞, Measurable F →
      (∫⁻ y, ENNReal.ofReal (J y) * F (S y) ∂μ) = ∫⁻ y, F y ∂μ) :
    μ.map T = μ.withDensity fun y => ENNReal.ofReal (J y) := by
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  rw [lintegral_map hF hT, lintegral_withDensity_eq_lintegral_mul μ hJ.ennreal_ofReal hF]
  simpa only [Pi.mul_apply, hinv] using
    (hc (fun y => F (T y)) (hF.comp hT)).symm

private theorem map_integrable
    (hm : μ.map T = μ.withDensity fun y => ENNReal.ofReal (J y))
    (hJ : Measurable J) (hp : ∀ᵐ z ∂μ, 0 < J z) {c : ℝ} (hb : ∀ᵐ z ∂μ, ‖J z‖ ≤ c)
    {f : Y → ℝ} (hf : Integrable f μ) : Integrable f (μ.map T) := by
  rw [hm, integrable_withDensity_iff_integrable_smul' hJ.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine (hf.bdd_mul hJ.aestronglyMeasurable hb).congr ?_
  filter_upwards [hp] with y hy
  rw [ENNReal.toReal_ofReal hy.le, smul_eq_mul]

private theorem inverse_change_real (hT : Measurable T) (hJ : Measurable J)
    (hinv : ∀ y, S (T y) = y) (hm : μ.map T = μ.withDensity fun y => ENNReal.ofReal (J y))
    (hp : ∀ᵐ z ∂μ, 0 < J z) {f : Y → ℝ} (hf : Integrable f (μ.map T))
    {U : Y → ℝ} (hU : Measurable (fun z => U (S z))) :
    (∫ y, f (T y) * U y ∂μ) = ∫ z, f z * (J z * U (S z)) ∂μ := by
  calc
    _ = ∫ z, f z * U (S z) ∂μ.map T := by
      rw [integral_map (f := fun z => f z * U (S z)) hT.aemeasurable (hf.aestronglyMeasurable.mul hU.aestronglyMeasurable)]
      simp only [hinv]
    _ = _ := by
      rw [hm, integral_withDensity_eq_integral_toReal_smul hJ.ennreal_ofReal
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      apply integral_congr_ae
      filter_upwards [hp] with z hz
      rw [ENNReal.toReal_ofReal hz.le, smul_eq_mul, mul_left_comm]

end Density

namespace World
variable {d : Shape} {G Y : Type} [Group G] [TopologicalSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] {μ : Measure Y} (W : World d G Y μ)

private theorem jac_meas (h : G) : Measurable (fun z => (W.A h z).det) :=
  (ContinuousLinearMap.continuous_det.comp (W.A_cont h)).measurable

theorem map_measure (h : G) :
    μ.map (W.T h) = μ.withDensity fun z => ENNReal.ofReal (W.A h⁻¹ z).det :=
  map_of_inverse_change (W.T_cont h).measurable (W.jac_meas h⁻¹)
    (fun z => by rw [← W.T_mul, mul_inv_cancel, W.T_one]) (W.change h⁻¹)

theorem map_ac (h : G) : μ.map (W.T h) ≪ μ := by
  rw [W.map_measure]
  exact withDensity_absolutelyContinuous _ _

theorem ae_comp (h : G) {P : Y → Prop} (ha : ∀ᵐ y ∂μ, P y) :
    ∀ᵐ y ∂μ, P (W.T h y) :=
  ae_of_ae_map (W.T_cont h).measurable.aemeasurable ((W.map_ac h).ae_le ha)

theorem ae_eq_comp (h : G) {α : Type*} {f g : Y → α} (he : f =ᵐ[μ] g) :
    (fun y => f (W.T h y)) =ᵐ[μ] fun y => g (W.T h y) :=
  W.ae_comp h (P := fun y => f y = g y) he

theorem integrable_map (h : G) {f : Y → ℝ} (hf : Integrable f μ) :
    Integrable f (μ.map (W.T h)) := by
  obtain ⟨c, _, hc⟩ := W.A_bound h⁻¹
  apply map_integrable (W.map_measure h) (W.jac_meas h⁻¹) (W.A_pos h⁻¹) (c := c) _ hf
  filter_upwards [hc, W.A_pos h⁻¹] with z hz hp
  rw [Real.norm_eq_abs, abs_of_pos hp]
  exact hz.2.1

theorem integrable_comp (h : G) {f : Y → ℝ} (hf : Integrable f μ) :
    Integrable (fun y => f (W.T h y)) μ :=
  (W.integrable_map h hf).comp_measurable (W.T_cont h).measurable

theorem integral_change (h : G) {f : Y → ℝ} (hf : Integrable f μ) (U : C(Y, ℝ)) :
    (∫ y, f (W.T h y) * U y ∂μ) =
      ∫ z, f z * ((W.A h⁻¹ z).det * U (W.T h⁻¹ z)) ∂μ :=
  inverse_change_real (W.T_cont h).measurable (W.jac_meas h⁻¹)
    (fun y => by rw [← W.T_mul, inv_mul_cancel, W.T_one]) (W.map_measure h)
    (W.A_pos h⁻¹) (W.integrable_map h hf) (U.continuous.comp (W.T_cont h⁻¹)).measurable

end World
end HTOrbit.R
