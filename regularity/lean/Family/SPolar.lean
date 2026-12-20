import Family.Base
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-! The angular integral of the radial function of a linear ellipsoid. -/
noncomputable section
namespace HTFamily
open Metric Set MeasureTheory

section General
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Nontrivial X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [μ.IsAddHaarMeasure]

private theorem polar_preimage (T : X →L[ℝ] X) (hT : T.det ≠ 0) :
    μ.real (T ⁻¹' ball 0 1) =
      ∫ x : ↥(sphere (0 : X) 1),
        (‖T x.val‖ ^ Module.finrank ℝ X)⁻¹ / (Module.finrank ℝ X : ℝ) ∂μ.toSphere := by
  let A : Set X := T ⁻¹' ball 0 1
  let S := (fun p : ↥(sphere (0 : X) 1) × Ioi (0 : ℝ) => p.2.val • p.1.val) ⁻¹' A
  have hs : MeasurableSet S :=
    (measurableSet_ball.preimage T.continuous.measurable).preimage (by fun_prop)
  have back : homeomorphUnitSphereProd X ⁻¹' S =
      ((↑) : ↥(({0} : Set X)ᶜ) → X) ⁻¹' A := by
    ext x
    change ((homeomorphUnitSphereProd X).symm (homeomorphUnitSphereProd X x)).val ∈ A ↔
      x.val ∈ A
    rw [Homeomorph.symm_apply_apply]
  have hmeas : (μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ X - 1))) S = μ A := by
    rw [← μ.measurePreserving_homeomorphUnitSphereProd.map_eq,
      Measure.map_apply (homeomorphUnitSphereProd X).measurable hs, back,
      comap_subtype_coe_apply (measurableSet_singleton _).compl,
      image_preimage_eq_inter_range, Subtype.range_coe]
    exact measure_sdiff_null (measure_singleton _)
  have hker : LinearMap.ker T.toLinearMap = ⊥ := by
    by_contra h
    exact hT (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr h)
  have hdim : 0 < Module.finrank ℝ X := Module.finrank_pos
  have hpos (x : ↥(sphere (0 : X) 1)) : 0 < ‖T x.val‖ := by
    apply norm_pos_iff.mpr
    intro hx
    exact ne_of_mem_sphere x.property one_ne_zero (LinearMap.ker_eq_bot'.mp hker x.val hx)
  rw [measureReal_def, integral_eq_lintegral_of_nonneg_ae]
  · change (μ A).toReal = _
    rw [← hmeas, Measure.prod_apply hs]
    apply congrArg ENNReal.toReal
    apply lintegral_congr
    intro x
    let R : Ioi (0 : ℝ) := ⟨‖T x.val‖⁻¹, inv_pos.mpr (hpos x)⟩
    have slice : Prod.mk x ⁻¹' S = Iio R := by
      ext t
      change T (t.val • x.val) ∈ ball 0 1 ↔ t.val < ‖T x.val‖⁻¹
      rw [mem_ball_zero_iff, map_smul, norm_smul, Real.norm_of_nonneg t.property.out.le,
        ← one_div, lt_div_iff₀ (hpos x)]
    rw [slice, Measure.volumeIoiPow_apply_Iio, Nat.sub_add_cancel hdim,
      Nat.cast_pred hdim, sub_add_cancel]
    simp only [R, inv_pow]
  · exact Filter.Eventually.of_forall fun x => div_nonneg
      (inv_nonneg.mpr (pow_nonneg (norm_nonneg _) _)) (Nat.cast_nonneg _)
  · exact Measurable.aestronglyMeasurable (by fun_prop)

private theorem polar_general (T : X →L[ℝ] X) (hT : T.det ≠ 0) :
    (∫ x : ↥(sphere (0 : X) 1), (‖T x.val‖ ^ Module.finrank ℝ X)⁻¹ ∂μ.toSphere) =
      μ.toSphere.real univ / |T.det| := by
  have h := polar_preimage μ T hT
  rw [integral_div, measureReal_def, Measure.addHaar_preimage_continuousLinearMap μ hT,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)] at h
  have hdim : (Module.finrank ℝ X : ℝ) ≠ 0 := (Nat.cast_pos.mpr Module.finrank_pos).ne'
  rw [(div_eq_iff hdim).mp h.symm, μ.toSphere_real_apply_univ, measureReal_def,
    abs_inv, div_eq_mul_inv]
  ring

end General

/-- The sphere average of the inverse radial Jacobian is the inverse determinant. -/
theorem polar_integral {d : ℕ} [NeZero d] (T : Matrix d) (hT : T.det ≠ 0) :
    (∫ x : ↥(Metric.sphere (0 : E d) 1), (‖T x.val‖ ^ (2*d))⁻¹
      ∂(volume : Measure (E d)).toSphere) =
      ((volume : Measure (E d)).toSphere).real Set.univ / |T.det| := by
  simpa only [E, I, finrank_euclideanSpace_fin] using polar_general volume T hT

end HTFamily
