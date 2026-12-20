import FiniteCritical.SpectralBISG

/-! Verification that the concrete complex operators in the statement of the
spectral input form a unitary representation of the projective quotient. -/

noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace Topology
namespace Critical.Spectral

theorem norm_square_complex {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : Lp ℂ 2 μ) : ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow, ← integral_complex_ofReal]
  refine (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) f).symm.trans ?_
  rw [L2.inner_def]
  apply integral_congr_ae
  exact Eventually.of_forall fun x =>
    (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (f x)).trans (Complex.ofReal_pow ‖f x‖ 2).symm

namespace MatGroup
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure]

theorem complexAction_norm (A : MatGroup E) (f : Lp ℂ 2 μ) :
    ‖complexAction μ A f‖ = ‖f‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_square_complex, norm_square_complex, ← pull_integral μ A⁻¹ (fun x => ‖f x‖)]
  apply integral_congr_ae
  filter_upwards [complexAction_spec μ A f] with x hx
  have hj : 0 ≤ halfJac A⁻¹ x := Real.sqrt_nonneg _
  rw [hx, norm_mul, Complex.norm_real, Real.norm_of_nonneg hj, pull]

theorem complexAction_one (f : Lp ℂ 2 μ) :
    complexAction μ 1 f = f := by
  apply Lp.ext
  filter_upwards [complexAction_spec μ 1 f] with x hx
  rw [hx, inv_one, halfJac, act_one, fderiv_id,
    show (ContinuousLinearMap.id ℝ E).det = 1 from LinearMap.det_id,
    abs_one, Real.sqrt_one, Complex.ofReal_one, one_mul]
  rfl

theorem complexAction_mul (A B : MatGroup E) (f : Lp ℂ 2 μ) :
    complexAction μ (A*B) f = complexAction μ A (complexAction μ B f) := by
  apply Lp.ext
  filter_upwards [complexAction_spec μ (A*B) f,
    complexAction_spec μ A (complexAction μ B f), act_ae μ A⁻¹ (complexAction_spec μ B f),
    domain_conull μ A⁻¹, act_ae μ A⁻¹ (domain_conull μ B⁻¹)]
    with x hx hy hz hd hd'
  rw [hx, hy, mul_inv_rev, halfJac_comp hd hd', ← act_comp B⁻¹ hd, hz, Complex.ofReal_mul]
  ring

def complexIsometry (A : MatGroup E) : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ where
  toFun := complexAction μ A
  norm_map' := complexAction_norm μ A
  map_add' f h := by
    apply Lp.ext
    filter_upwards [complexAction_spec μ A (f+h), complexAction_spec μ A f,
      complexAction_spec μ A h, act_ae μ A⁻¹ (Lp.coeFn_add f h),
      Lp.coeFn_add (complexAction μ A f) (complexAction μ A h)] with x hx hf hh hfh ho
    simp only [ho, hx, hfh, Pi.add_apply, hf, hh, mul_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [complexAction_spec μ A (c • f), complexAction_spec μ A f,
      act_ae μ A⁻¹ (Lp.coeFn_smul c f), Lp.coeFn_smul c (complexAction μ A f)]
      with x hx hf hcf ho
    simp only [RingHom.id_apply, ho, hx, hcf, Pi.smul_apply, hf, smul_eq_mul, mul_left_comm]


theorem projectiveAction_one (f : Lp ℂ 2 μ) :
    projectiveAction μ 1 f = f := by
  rw [← map_one (quotient (E := E)), projectiveAction_lift]
  exact complexAction_one μ f

theorem projectiveAction_mul (a b : PSL E) (f : Lp ℂ 2 μ) :
    projectiveAction μ (a*b) f = projectiveAction μ a (projectiveAction μ b f) := by
  obtain ⟨A, rfl⟩ := quotient_surj a
  obtain ⟨B, rfl⟩ := quotient_surj b
  rw [← map_mul, projectiveAction_lift, projectiveAction_lift, projectiveAction_lift]
  exact complexAction_mul μ _ _ f

/-- Each motion has an inverse and acts by a complex linear isometry. -/
def projectiveUnitary (a : PSL E) : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ :=
  LinearIsometryEquiv.ofSurjective (complexIsometry μ (representative a).val) (by
    intro f
    refine ⟨projectiveAction μ a⁻¹ f, ?_⟩
    change projectiveAction μ a (projectiveAction μ a⁻¹ f) = f
    rw [← projectiveAction_mul, mul_inv_cancel, projectiveAction_one])

/-- The complex action used in CorollaryC, as a unitary representation. -/
def projectiveRep : PSL E →* (Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ) where
  toFun := projectiveUnitary μ
  map_one' := by
    apply LinearIsometryEquiv.ext
    exact projectiveAction_one μ
  map_mul' a b := by
    apply LinearIsometryEquiv.ext
    exact projectiveAction_mul μ a b

theorem projectiveRep_apply (a : PSL E) (f : Lp ℂ 2 μ) :
    projectiveRep μ a f = projectiveAction μ a f := rfl

end MatGroup
end Critical.Spectral

