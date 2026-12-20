import Orbit.CDet
import Orbit.WBase
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Topology.Metrizable.Urysohn

/-! # Change of variables for supported actors and the limiting measure -/
noncomputable section
namespace HTOrbit.Mx
open MeasureTheory Filter Metric
open scoped ENNReal Topology

variable {d : Shape}

/-- A supported diffeomorphism carries the support region onto itself. -/
theorem image_region {s : Set (E d)} {h : D d} (hS : Critical.Shift.Supported s h) :
    h '' s = s := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact hS.maps hx
  · intro x hx
    exact ⟨h⁻¹ x, hS.inv.maps hx, h.apply_symm_apply x⟩

/-- Signed Jacobian change of variables on a prescribed measurable support. -/
theorem integral_supported_change {C : ℝ} {s : Set (E d)} {h : D d}
    (hh : ctrl C h) (hs : MeasurableSet s) (hS : Critical.Shift.Supported s h)
    (W : Scalar d) :
    (∫ x in s, jac h x * W (h x)) = ∫ x in s, W x := by
  have he := integral_image_eq_integral_abs_det_fderiv_smul volume hs
    (fun x _ => (hh.1.regular.differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt)
    h.injective.injOn W
  rw [image_region hS] at he
  change (∫ x in s, W x) = ∫ x in s, |jac h x| • W (h x) at he
  simpa only [smul_eq_mul, abs_of_pos (hh.det_pos _)] using he.symm

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure Y} [IsFiniteMeasure μ] {T : Y → Y} {J : Y → ℝ}

/-- Equality on continuous real tests determines the weighted pushforward. -/
theorem change_measure (hT : Continuous T) (hJ : Continuous J)
    (hpos : ∀ᵐ y ∂μ, 0 < J y)
    (h : ∀ W : Y → ℝ, Continuous W → (∫ y, J y * W (T y) ∂μ) = ∫ y, W y ∂μ) :
    (μ.withDensity (fun y => ENNReal.ofReal (J y))).map T = μ := by
  have hi : Integrable J μ :=
    integrableOn_univ.mp (hJ.continuousOn.integrableOn_compact isCompact_univ)
  let : IsFiniteMeasure (μ.withDensity fun y => ENNReal.ofReal (J y)) :=
    isFiniteMeasure_withDensity_ofReal hi.hasFiniteIntegral
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro W
  rw [integral_map (f := fun y => W y) hT.measurable.aemeasurable
      W.continuous.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hJ.measurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine Eq.trans (integral_congr_ae ?_) (h W W.continuous)
  filter_upwards [hpos] with y hy
  rw [ENNReal.toReal_ofReal hy.le, smul_eq_mul]

theorem change_of_continuous (hT : Continuous T) (hJ : Continuous J)
    (hpos : ∀ᵐ y ∂μ, 0 < J y)
    (h : ∀ W : Y → ℝ, Continuous W → (∫ y, J y * W (T y) ∂μ) = ∫ y, W y ∂μ)
    (f : Y → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ y, ENNReal.ofReal (J y) * f (T y) ∂μ) = ∫⁻ y, f y ∂μ := by
  have he := lintegral_withDensity_eq_lintegral_mul μ hJ.measurable.ennreal_ofReal
    (hf.comp hT.measurable)
  exact he.symm.trans ((lintegral_map hf hT.measurable).symm.trans
    (congrArg (fun ν => ∫⁻ y, f y ∂ν) (change_measure hT hJ hpos h)))

/-- Exact changes of variables on the spatial ball pass through the common
weak limit and then hold for every nonnegative measurable test. -/
theorem change_of_weak {N : ℕ → ℕ} {R : ℝ} {a : Maps d}
    {marks : ℕ → ℕ → E d → Y} {A : Y → Matrix d}
    (ha : uniformD a)
    (hs : ∀ m, Critical.Shift.Supported (closedBall (0 : E d) R) (a m))
    (hT : Continuous T) (hA : Continuous A)
    (hTm : ∀ m k x, T (marks m k x) = marks m k (a m x))
    (hAm : ∀ m k x, A (marks m k x) = fderiv ℝ (a m : E d → E d) x)
    (hw : ∀ W : C(Y,ℝ), Tendsto (fun m => avg fun k : Fin (N m) =>
      ∫ x in closedBall (0 : E d) R, W (marks m k.val x)) (hyperfilter ℕ).toFilter
      (𝓝 (∫ y, W y ∂μ)))
    (hpos : ∀ᵐ y ∂μ, 0 < (A y).det)
    (f : Y → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ y, ENNReal.ofReal (A y).det * f (T y) ∂μ) = ∫⁻ y, f y ∂μ := by
  have hJ : Continuous (fun y => (A y).det) := ContinuousLinearMap.continuous_det.comp hA
  refine change_of_continuous hT hJ hpos ?_ f hf
  intro W hW
  let Jw : C(Y,ℝ) := ⟨fun y => (A y).det * W (T y), hJ.mul (hW.comp hT)⟩
  obtain ⟨_, _, hc⟩ := ha
  refine tendsto_nhds_unique ((hw Jw).congr ?_) (hw ⟨W,hW⟩)
  intro m
  apply congrArg avg
  funext k
  change (∫ x in closedBall (0 : E d) R, (A (marks m k.val x)).det *
    W (T (marks m k.val x))) = ∫ x in closedBall (0 : E d) R, W (marks m k.val x)
  simp only [hTm, hAm]
  exact integral_supported_change (hc m) isClosed_closedBall.measurableSet (hs m)
    (fun x => W (marks m k.val x))

end HTOrbit.Mx
