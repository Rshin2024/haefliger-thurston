import Pair.SBase
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Extending a Lipschitz frequency test by zero -/
noncomputable section
namespace HTPair.S
open MeasureTheory Metric

variable {d : Shape} {C : ℝ} {F : Freq d → ℝ}

theorem mass_real_pos (d : Shape) : 0 < volume.real (window d) :=
  ENNReal.toReal_pos (mass_pos d).ne' (mass_lt_top d).ne

theorem Test.continuous (h : Test C F) : Continuous F := by
  have hl : LipschitzWith (Real.toNNReal C) F := by
    refine LipschitzWith.of_dist_le_mul (fun q r => ?_)
    rw [Real.dist_eq]
    exact (h.2 q r).trans (mul_le_mul_of_nonneg_right C.le_coe_toNNReal dist_nonneg)
  exact hl.continuous

theorem Test.int (h : Test C F) : Integrable F (law d) :=
  h.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem ext_at (q : Freq d) : ext0 F q.val = F q := by
  simp [ext0, q.property]

private theorem ext_off {x : E d} (hx : x ∉ window d) : ext0 F x = 0 := by
  simp [ext0, hx]

theorem Test.ext_int (h : Test C F) : Integrable (ext0 F) := by
  have hc : ContinuousOn (ext0 F) (window d) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact h.continuous.congr fun q => (ext_at q).symm
  have hi : IntegrableOn (ext0 F) (window d) :=
    hc.integrableOn_compact (isCompact_closedBall _ _)
  have he : (window d).indicator (ext0 F) = ext0 F :=
    Set.indicator_eq_self.mpr fun _ hx => by
      by_contra hh
      exact hx (ext_off hh)
  exact he ▸ hi.integrable_indicator measurableSet_closedBall

/-- The Fourier integral with the probability law is the ambient integral
of the extended test divided by the volume of the frequency window. -/
theorem Test.ext_osc (h : Test C F) (v : E d) :
    volume.real (window d) * osc v F = ∫ x : E d, Real.cos (inner ℝ x v) * ext0 F x := by
  let f (x : E d) := Real.cos (inner ℝ x v) * ext0 F x
  let i : Freq d → E d := Subtype.val
  have he : MeasurableEmbedding i := MeasurableEmbedding.subtype_coe measurableSet_closedBall
  have hf : Continuous (f ∘ i) := by
    have hc : Continuous (fun q : Freq d => Real.cos (inner ℝ q.val v)) := by fun_prop
    simpa only [Function.comp_def, Pi.mul_def, f, i, ext_at] using hc.mul h.continuous
  have hm : AEStronglyMeasurable f ((law d).map i) :=
    he.aestronglyMeasurable_map_iff.mpr hf.aestronglyMeasurable
  have heq : (∫ x, f x ∂(law d).map i) = osc v F := by
    rw [integral_map he.measurable.aemeasurable hm]
    simp only [f, i, ext_at, osc]
  change volume.real (window d) * osc v F = ∫ x, f x
  dsimp only [i] at heq
  rw [← heq, law_map, integral_smul_measure,
    ENNReal.toReal_inv, smul_eq_mul, ← mul_assoc]
  have hvol : (mass d).toReal = volume.real (window d) := rfl
  rw [hvol, mul_inv_cancel₀ (mass_real_pos d).ne', one_mul]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by simp [f, ext_off hx]

end HTPair.S
