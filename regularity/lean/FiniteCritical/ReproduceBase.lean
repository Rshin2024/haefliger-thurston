import FiniteCritical.ReproduceDefs
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Local L¹ bounds for every derivative of a compact smoothing kernel

The derivative always falls on the smooth kernel. Scale the argument of
the input first, then scale the output back. This keeps a single unit
kernel in all the regularity and support estimates.
-/

noncomputable section
namespace Critical.Reproduce

open MeasureTheory Metric
open scoped ContDiff Convolution Pointwise

variable {E U V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (μ : Measure E) [μ.IsAddHaarMeasure]

theorem integrable_norm_ball {f : E → E} (hf : Continuous f) (x : E) (s : ℝ) :
    IntegrableOn (fun y => ‖f y‖) (ball x s) μ :=
  (hf.norm.continuousOn.integrableOn_compact (isCompact_closedBall x s)).mono_set
    ball_subset_closedBall

/-- The local mass bound at order zero, allowing a general bilinear map
so the same statement applies after differentiating. -/
theorem convolution_local (L : U →L[ℝ] E →L[ℝ] V) {K : E → U}
    (hK : Continuous K) (hc : HasCompactSupport K) (ht : tsupport K ⊆ ball 0 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : E → E), Continuous f → ∀ x,
      ‖(K ⋆[L,μ] f) x‖ ≤ C * ∫ z in ball x 1, ‖f z‖ ∂μ := by
  obtain ⟨A,hA⟩ := hc.exists_bound_of_continuous hK
  have ha := (norm_nonneg _).trans (hA 0)
  refine ⟨‖L‖*A,by positivity,?_⟩
  intro f hf x
  have : Measure.Regular μ := by infer_instance
  have hI := (convolutionExistsAt_iff_integrable_swap (μ := μ)).mp
    (hc.convolutionExists_left L hK hf.locallyIntegrable x)
  have hz : ∀ z ∉ ball x 1, L (K (x-z)) (f z) = 0 := by
    intro z hz
    have h0 : K (x-z) = 0 := image_eq_zero_of_notMem_tsupport (fun h => hz (by
      have he := ht h
      rwa [mem_ball_zero_iff, ← dist_eq_norm, dist_comm, ← mem_ball] at he))
    simp [h0]
  rw [convolution_eq_swap, ← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  apply (norm_integral_le_integral_norm _).trans
  rw [← integral_const_mul]
  apply integral_mono hI.norm.integrableOn ((integrable_norm_ball μ hf x 1).const_mul _)
  intro z
  exact ((L _).le_opNorm _).trans (mul_le_mul_of_nonneg_right
    ((L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hA _) (norm_nonneg _))) (norm_nonneg _))

theorem convolution_jet (L : U →L[ℝ] E →L[ℝ] V) {K : E → U}
    (hK : ContDiff ℝ ∞ K) (hc : HasCompactSupport K) (ht : tsupport K ⊆ ball 0 1)
    (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : E → E, Continuous f → ∀ x,
      ‖iteratedFDeriv ℝ k (K ⋆[L,μ] f) x‖ ≤ C * ∫ z in ball x 1, ‖f z‖ ∂μ := by
  induction k generalizing U V with
  | zero =>
    simpa only [norm_iteratedFDeriv_zero] using convolution_local μ L hK.continuous hc ht
  | succ k ih =>
    obtain ⟨C,hC,h⟩ := ih (L.precompL E) (hK.fderiv_right (m:=∞) (by simp))
      (hc.fderiv ℝ) ((tsupport_fderiv_subset _).trans ht)
    refine ⟨C,hC,?_⟩
    intro f hf x
    have : Measure.Regular μ := by infer_instance
    have hd : fderiv ℝ (K ⋆[L,μ] f) = fderiv ℝ K ⋆[L.precompL E,μ] f :=
      funext fun y => (hc.hasFDerivAt_convolution_left L (hK.of_le (by simp))
        hf.locallyIntegrable y).fderiv
    rw [← norm_iteratedFDeriv_fderiv,hd]
    exact h f hf x

/-- Radius one half leaves room for taking the closure of the support. -/
def unitBump (E : Type) [NormedAddCommGroup E] : ContDiffBump (0:E) :=
  ⟨1/4,1/2,by norm_num,by norm_num⟩

def base (s : ℝ) (f : E → E) (x : E) : E :=
  ∫ z, (unitBump E).normed μ z • f (x - s • z) ∂μ

variable {s : ℝ} {f g : E → E}

omit [BorelSpace E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem base_eq (hs : 0 < s) (f : E → E) :
    base μ s f = fun x =>
      ((unitBump E).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ,μ]
        (fun z => f (s • z)) : E → E) (s⁻¹ • x) := by
  funext x
  rw [base, convolution_lsmul]
  simp_rw [smul_sub, smul_inv_smul₀ hs.ne']

theorem base_integrable (s : ℝ) (hf : Continuous f) (x : E) :
    Integrable (fun z => (unitBump E).normed μ z • f (x - s • z)) μ :=
  ((unitBump E).continuous_normed.smul
    (hf.comp (continuous_const.sub (continuous_const.smul continuous_id)))).integrable_of_hasCompactSupport
    (HasCompactSupport.smul_right (f' := fun z => f (x - s • z))
      (unitBump E).hasCompactSupport_normed)

theorem base_smooth (hs : 0 < s) (hf : Continuous f) : ContDiff ℝ ∞ (base μ s f) := by
  rw [base_eq μ hs]
  have h : Continuous (fun z : E => f (s • z)) := hf.comp (continuous_const.smul continuous_id)
  have hh : ContDiff ℝ ∞ ((unitBump E).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ,μ]
      (fun z => f (s • z)) : E → E) :=
    ((unitBump E).hasCompactSupport_normed (μ:=μ)).contDiff_convolution_left _
      (unitBump E).contDiff_normed h.locallyIntegrable
  exact hh.comp (contDiff_id.const_smul _)

/-- Keep the power from the Haar change of variables separate from the
derivative power until the final normalization by volume. -/
theorem base_bound (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {s : ℝ} {f : E → E}, 0 < s → Continuous f → ∀ x,
      ‖iteratedFDeriv ℝ k (base μ s f) x‖ ≤
        C * (s^k)⁻¹ * (s^Module.finrank ℝ E)⁻¹ * ∫ z in ball x s, ‖f z‖ ∂μ := by
  have ht : tsupport ((unitBump E).normed μ) ⊆ ball 0 1 := by
    rw [ContDiffBump.tsupport_normed_eq]
    exact closedBall_subset_ball (by change (1:ℝ)/2 < 1; norm_num)
  let L := ContinuousLinearMap.lsmul ℝ ℝ (E := E)
  obtain ⟨C,hC,h⟩ := convolution_jet μ L (unitBump E).contDiff_normed
    (unitBump E).hasCompactSupport_normed ht k
  refine ⟨C,hC,?_⟩
  intro s f hs hf x
  let v := fun z : E => f (s • z)
  have hv : Continuous v := hf.comp (continuous_const.smul continuous_id)
  have hh : ContDiff ℝ k ((unitBump E).normed μ ⋆[L,μ] v) :=
    ((unitBump E).hasCompactSupport_normed (μ:=μ)).contDiff_convolution_left L
      (unitBump E).contDiff_normed hv.locallyIntegrable
  have hchange : (∫ z in ball (s⁻¹ • x) 1, ‖v z‖ ∂μ) =
      (s^Module.finrank ℝ E)⁻¹ * ∫ z in ball x s, ‖f z‖ ∂μ := by
    have he := Measure.setIntegral_comp_smul_of_pos μ (fun y => ‖f y‖)
      (ball (s⁻¹ • x) 1) hs
    rw [_root_.smul_ball hs.ne', smul_inv_smul₀ hs.ne', Real.norm_of_nonneg hs.le,
      mul_one, smul_eq_mul] at he
    exact he
  rw [base_eq μ hs]
  change ‖iteratedFDeriv ℝ k (fun y => ((unitBump E).normed μ ⋆[L,μ] v) (s⁻¹ • y)) x‖ ≤ _
  rw [iteratedFDeriv_comp_const_smul _ hh, norm_smul,
    Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr hs.le) _), inv_pow]
  refine (mul_le_mul_of_nonneg_left (h v hv (s⁻¹ • x)) (by positivity)).trans ?_
  rw [hchange]
  exact le_of_eq (by ring)

end Critical.Reproduce
