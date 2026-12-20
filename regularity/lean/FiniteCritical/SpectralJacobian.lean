import FiniteCritical.SpectralExpansion
import Mathlib.MeasureTheory.Function.Jacobian

/-! The concrete half-density action and change of variables on a Euclidean chart. -/

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace ENNReal ContDiff
namespace Critical.Spectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- Square-root Jacobian of the inverse coordinate change. -/
def invHalfJac (g : E ≃ₜ E) (y : E) : ℝ :=
  Real.sqrt |(fderiv ℝ g.symm y).det|

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem invHalfJac_continuous (g : E ≃ₜ E) (hi : ContDiff ℝ 1 g.symm) :
    Continuous (invHalfJac g) :=
  Real.continuous_sqrt.comp (Continuous.abs
    (ContinuousLinearMap.continuous_det.comp (hi.continuous_fderiv one_ne_zero)))

theorem pull_ae (g : E ≃ₜ E) (h : ContDiff ℝ 1 g) {p : E → Prop}
    (hp : ∀ᵐ x ∂μ, p x) : ∀ᵐ y ∂μ, p (g.symm y) := by
  have e : {y | ¬p (g.symm y)} = g '' {x | ¬p x} := by
    exact (show g '' {x | ¬p x} = g.symm ⁻¹' {x | ¬p x} from
      g.toEquiv.image_eq_preimage_symm _).symm
  rw [ae_iff, e]
  exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero μ
    (h.differentiable one_ne_zero).differentiableOn (ae_iff.mp hp)

/-- The raw representative before passing to equivalence classes. -/
def densityPull (g : E ≃ₜ E) (f : E → ℝ) (y : E) : ℝ :=
  invHalfJac g y * f (g.symm y)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem densityPull_sq (g : E ≃ₜ E) (f : E → ℝ) (y : E) :
    densityPull g f y ^ 2 = |(fderiv ℝ g.symm y).det| • (f (g.symm y)) ^ 2 := by
  rw [densityPull, invHalfJac, mul_pow, Real.sq_sqrt (abs_nonneg _), smul_eq_mul]

theorem densityPull_mem (g : E ≃ₜ E) (hi : ContDiff ℝ 1 g.symm) (f : Lp ℝ 2 μ) :
    MemLp (densityPull g f) 2 μ := by
  have hm : StronglyMeasurable (densityPull g f) :=
    (invHalfJac_continuous g hi).stronglyMeasurable.mul
      ((Lp.stronglyMeasurable f).comp_measurable g.symm.continuous.measurable)
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
  have hd : ∀ x ∈ Set.univ, HasFDerivWithinAt g.symm (fderiv ℝ g.symm x) Set.univ x :=
    fun x _ => ((hi.differentiable one_ne_zero) x).hasFDerivAt.hasFDerivWithinAt
  have he := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul μ MeasurableSet.univ
    hd g.symm.injective.injOn (fun x => f x ^ 2)
  rw [Set.image_univ_of_surjective g.symm.surjective, integrableOn_univ, integrableOn_univ] at he
  simp only [densityPull_sq]
  exact he.mp (Lp.memLp f).integrable_sq

theorem densityPull_integral (g : E ≃ₜ E) (hi : ContDiff ℝ 1 g.symm) (f : E → ℝ) :
    (∫ y, densityPull g f y ^ 2 ∂μ) = ∫ x, f x ^ 2 ∂μ := by
  have hd : ∀ x ∈ Set.univ, HasFDerivWithinAt g.symm (fderiv ℝ g.symm x) Set.univ x :=
    fun x _ => ((hi.differentiable one_ne_zero) x).hasFDerivAt.hasFDerivWithinAt
  have he := integral_image_eq_integral_abs_det_fderiv_smul μ MeasurableSet.univ
    hd g.symm.injective.injOn (fun x => f x ^ 2)
  rw [Set.image_univ_of_surjective g.symm.surjective, setIntegral_univ, setIntegral_univ] at he
  simp only [densityPull_sq]
  exact he.symm

def densityVec (g : E ≃ₜ E) (hi : ContDiff ℝ 1 g.symm) (f : Lp ℝ 2 μ) : Lp ℝ 2 μ :=
  (densityPull_mem μ g hi f).toLp _

theorem densityVec_ae (g : E ≃ₜ E) (hi : ContDiff ℝ 1 g.symm) (f : Lp ℝ 2 μ) :
    ∀ᵐ y ∂μ, densityVec μ g hi f y = invHalfJac g y * f (g.symm y) :=
  (densityPull_mem μ g hi f).coeFn_toLp

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem l2_norm_square (f : Lp ℝ 2 μ) :
    ‖f‖ ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [Real.inner_apply, sq]

theorem densityVec_norm (g : E ≃ₜ E) (hi : ContDiff ℝ 1 g.symm) (f : Lp ℝ 2 μ) :
    ‖densityVec μ g hi f‖ = ‖f‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [l2_norm_square, l2_norm_square, ← densityPull_integral μ g hi f]
  apply integral_congr_ae
  filter_upwards [densityVec_ae μ g hi f] with x hx
  exact congrArg (fun t : ℝ => t ^ 2) hx

/-- The half-density action on real L² is a linear isometry. -/
def halfDensityLI (g : E ≃ₜ E) (h : ContDiff ℝ 1 g) (hi : ContDiff ℝ 1 g.symm) :
    Lp ℝ 2 μ →ₗᵢ[ℝ] Lp ℝ 2 μ where
  toFun := densityVec μ g hi
  norm_map' := densityVec_norm μ g hi
  map_add' f v := by
    apply Lp.ext
    filter_upwards [densityVec_ae μ g hi (f+v), densityVec_ae μ g hi f, densityVec_ae μ g hi v,
      pull_ae μ g h (Lp.coeFn_add f v), Lp.coeFn_add (densityVec μ g hi f) (densityVec μ g hi v)]
      with x hx hf hv hfv ho
    simp only [ho, hx, hfv, Pi.add_apply, hf, hv, mul_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [densityVec_ae μ g hi (c • f), densityVec_ae μ g hi f,
      pull_ae μ g h (Lp.coeFn_smul c f), Lp.coeFn_smul c (densityVec μ g hi f)] with x hx hf hcf ho
    simp only [RingHom.id_apply, ho, hx, hcf, Pi.smul_apply, hf, smul_eq_mul,
      mul_left_comm]

def halfDensity (g : E ≃ₜ E) (h : ContDiff ℝ 1 g) (hi : ContDiff ℝ 1 g.symm) :
    Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  (halfDensityLI μ g h hi).toContinuousLinearMap

theorem halfDensity_norm (g : E ≃ₜ E) (h : ContDiff ℝ 1 g) (hi : ContDiff ℝ 1 g.symm)
    (f : Lp ℝ 2 μ) : ‖halfDensity μ g h hi f‖ = ‖f‖ :=
  densityVec_norm μ g hi f

theorem halfDensity_ae (g : E ≃ₜ E) (h : ContDiff ℝ 1 g) (hi : ContDiff ℝ 1 g.symm)
    (f : Lp ℝ 2 μ) :
    ∀ᵐ y ∂μ, halfDensity μ g h hi f y = invHalfJac g y * f (g.symm y) :=
  densityVec_ae μ g hi f

theorem halfDensity_spec (g : E ≃ₜ E) (h : ContDiff ℝ 1 g) (hi : ContDiff ℝ 1 g.symm)
    {z : Lp ℝ 2 μ} {v : E → ℝ} (hz : (z : E → ℝ) =ᵐ[μ] v) :
    (halfDensity μ g h hi z : E → ℝ) =ᵐ[μ]
      fun x => Real.sqrt |(fderiv ℝ g.symm x).det| * v (g.symm x) := by
  filter_upwards [halfDensity_ae μ g h hi z, pull_ae μ g h hz] with y hy hv
  rw [hy, hv]
  rfl

theorem halfDensity_indicatorAction (g : E ≃ₜ E) (h : ContDiff ℝ 1 g)
    (hi : ContDiff ℝ 1 g.symm) {B D : Set E} {C : ℝ}
    (hg : Set.MapsTo g B D) (hC : ∀ x ∈ B, invHalfJac g (g x) ≤ C) :
    IndicatorAction μ B D C g (halfDensity μ g h hi) := by
  refine indicatorAction_of_equiv (g := g.toMeasurableEquiv) (J := invHalfJac g) hg
    (fun x hx => ⟨Real.sqrt_nonneg _, hC x hx⟩)
    (fun _ _ _ _ => halfDensity_norm μ g h hi _) ?_
  intro s hs hf _
  exact halfDensity_spec μ g h hi indicatorConstLp_coeFn

end Critical.Spectral

