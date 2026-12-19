import FactorMean

/-!
# L² bound for a signed compact kernel at every scale

The estimate is intentionally insensitive to constants at this step.
It is used on derivatives of the fixed smoothing kernel.
-/

noncomputable section
namespace HaefligerThurston.Factor.Kernel
open MeasureTheory Set
open scoped ENNReal

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  (μ : Measure X) [μ.IsAddHaarMeasure]

def blur (N : ℝ) (ρ : X → ℝ) (f : X → E) (x : X) :=
  ∫ v, ρ v • f (x + N⁻¹ • v) ∂μ

variable {ρ : X → ℝ} {f : X → E}

omit [NormedSpace ℝ X] [FiniteDimensional ℝ X] in
lemma cauchy (hρ : Continuous ρ) (hf : Continuous f) {K : Set X} (hk : IsCompact K) :
    ‖∫ v in K, ρ v • f v ∂μ‖^2 ≤
      (∫ v in K, ‖ρ v‖^2 ∂μ) * (∫ v in K, ‖f v‖^2 ∂μ) := by
  have hr : MemLp (fun v => ‖ρ v‖) (ENNReal.ofReal 2) (μ.restrict K) := by
    norm_num
    exact (memLp_two_iff_integrable_sq hρ.norm.aestronglyMeasurable).mpr
      (ContinuousOn.integrableOn_compact hk (by fun_prop))
  have hg : MemLp (fun v => ‖f v‖) (ENNReal.ofReal 2) (μ.restrict K) := by
    norm_num
    exact (memLp_two_iff_integrable_sq hf.norm.aestronglyMeasurable).mpr
      (ContinuousOn.integrableOn_compact hk (by fun_prop))
  have he := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall fun v => norm_nonneg (ρ v))
    (Filter.Eventually.of_forall fun v => norm_nonneg (f v)) hr hg
  have hh := norm_integral_le_integral_norm (μ := μ.restrict K) (fun v => ρ v • f v)
  simp only [norm_smul] at hh
  norm_num at he
  apply (pow_le_pow_left₀ (norm_nonneg _) (hh.trans he) 2).trans_eq
  rw [mul_pow, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  simp

omit [NormedSpace ℝ E] in
lemma shift_average (N : ℝ) (hf : Continuous f) (hk : HasCompactSupport f)
    {K : Set X} (hK : IsCompact K) :
    (∫ x, (∫ v in K, ‖f (x+N⁻¹ • v)‖^2 ∂μ) ∂μ) =
      μ.real K * ∫ x, ‖f x‖^2 ∂μ := by
  let F := fun x v => ‖f (x+N⁻¹ • v)‖^2
  have hc : Continuous (Function.uncurry F) := by unfold Function.uncurry F; fun_prop
  let T := fun z : X × X => z.1 - N⁻¹ • z.2
  let L := T '' (tsupport f ×ˢ K)
  have hL : IsCompact L := (hk.isCompact.prod hK).image (show Continuous T by unfold T; fun_prop)
  have hi : Integrable (Function.uncurry F) (μ.prod (μ.restrict K)) := by
    have hsup : ∀ᵐ z ∂(μ.prod (μ.restrict K)), z ∉ L ×ˢ K → Function.uncurry F z = 0 := by
      filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ.restrict K)).ae
        (ae_restrict_mem hK.measurableSet)] with z hv
      rcases z with ⟨x,v⟩
      intro hn
      have hz : f (x+N⁻¹ • v) = 0 := by
        by_contra h
        exact hn ⟨⟨(x+N⁻¹ • v,v),⟨subset_tsupport f h,hv⟩,add_sub_cancel_right ..⟩,hv⟩
      simp [Function.uncurry,F,hz]
    have hint : IntegrableOn (Function.uncurry F) (L ×ˢ K) (μ.prod (μ.restrict K)) :=
      hc.continuousOn.integrableOn_compact (hL.prod hK)
    exact hint.integrable_of_ae_notMem_eq_zero hsup
  have he (v : X) : (∫ x, F x v ∂μ) = ∫ x, ‖f x‖^2 ∂μ :=
    integral_add_right_eq_self (fun x => ‖f x‖^2) (N⁻¹ • v)
  apply (integral_integral_swap hi).trans
  simp only [he, setIntegral_const, smul_eq_mul]

def kernelCost (ρ : X → ℝ) :=
  (∫ v in tsupport ρ, ‖ρ v‖^2 ∂μ) * μ.real (tsupport ρ)

theorem blur_bound (N : ℝ) (hρ : Continuous ρ) (hr : HasCompactSupport ρ)
    (hf : Continuous f) (hk : HasCompactSupport f) :
    (∫ x, ‖blur μ N ρ f x‖^2 ∂μ) ≤ kernelCost μ ρ * ∫ x, ‖f x‖^2 ∂μ := by
  let K := tsupport ρ
  let F := fun x v => ‖f (x+N⁻¹ • v)‖^2
  have hc : Continuous (fun x => ∫ v in K, F x v ∂μ) := by
    apply continuous_parametric_integral_of_continuous _ hr.isCompact
    unfold Function.uncurry F; fun_prop
  have hkc : HasCompactSupport (fun x => ∫ v in K, F x v ∂μ) := by
    let T := fun z : X × X => z.1 - N⁻¹ • z.2
    apply HasCompactSupport.intro ((hk.isCompact.prod hr.isCompact).image
      (show Continuous T by unfold T; fun_prop))
    intro x hx
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro v hv
    have hz : f (x+N⁻¹ • v) = 0 := by
      by_contra h
      exact hx ⟨(x+N⁻¹ • v,v),⟨subset_tsupport f h,hv⟩,add_sub_cancel_right ..⟩
    simp [F,hz]
  unfold kernelCost
  rw [mul_assoc, ← shift_average μ N hf hk hr.isCompact, ← integral_const_mul]
  apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    ((hc.integrable_of_hasCompactSupport hkc).const_mul _)
  apply Filter.Eventually.of_forall
  intro x
  have hz : ∀ v ∉ K, ρ v • f (x+N⁻¹ • v) = 0 := by
    intro v hv
    have he : ρ v = 0 := by
      by_contra hn
      exact hv (subset_tsupport ρ hn)
    rw [he,zero_smul]
  dsimp only
  rw [blur, ← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  exact cauchy μ hρ (show Continuous (fun v => f (x+N⁻¹ • v)) by fun_prop) hr.isCompact

end HaefligerThurston.Factor.Kernel
