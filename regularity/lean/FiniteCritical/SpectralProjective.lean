import FiniteCritical.SpectralLocal
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
Projective motions in a single affine chart. Every excluded pole set is null for
additive Haar measure. This permits a direct L² model of the representation
without a formalization of smooth manifolds or quotient projective coordinates.
-/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff

namespace Critical.Spectral

abbrev MatGroup (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  (ProjectiveParam E)ˣ

namespace MatGroup
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def denom (A : MatGroup E) (x : E) : ℝ := ((A : ProjectiveParam E) (x,1)).2

def domain (A : MatGroup E) : Set E := {x | denom A x ≠ 0}

abbrev act (A : MatGroup E) : E → E := projective (A : ProjectiveParam E)

theorem domain_open (A : MatGroup E) : IsOpen (domain A) := by
  have h : Continuous (denom A) :=
    ((A : ProjectiveParam E).continuous.comp (continuous_id.prodMk continuous_const)).snd
  exact isOpen_ne_fun h continuous_const

theorem smoothAt {A : MatGroup E} {x : E} (hx : x ∈ domain A) :
    ContDiffAt ℝ ∞ (act A) x := by
  have h : ContDiff ℝ ∞ (fun y : E => (A : ProjectiveParam E) (y,1)) :=
    (A : ProjectiveParam E).contDiff.comp (contDiff_id.prodMk contDiff_const)
  exact (h.snd.contDiffAt.inv hx).smul h.fst.contDiffAt

theorem lift_formula {A : MatGroup E} {x : E} (hx : x ∈ domain A) :
    (act A x, (1 : ℝ)) = (denom A x)⁻¹ • (A : ProjectiveParam E) (x,1) := by
  exact Prod.ext rfl (inv_mul_cancel₀ hx).symm

theorem lift_comp (A : MatGroup E) {B : MatGroup E} {x : E} (hx : x ∈ domain B) :
    (A : ProjectiveParam E) (act B x, 1) =
      (denom B x)⁻¹ • ((A * B : MatGroup E) : ProjectiveParam E) (x,1) := by
  rw [lift_formula hx, map_smul, Units.val_mul, mul_apply_eq_comp]

theorem denom_comp (A : MatGroup E) {B : MatGroup E} {x : E} (hx : x ∈ domain B) :
    denom A (act B x) = (denom B x)⁻¹ * denom (A * B) x :=
  congrArg Prod.snd (lift_comp A hx)

@[simp] theorem denom_one (x : E) : denom (1 : MatGroup E) x = 1 := rfl

@[simp] theorem act_one : act (1 : MatGroup E) = id := by
  funext x
  change (1 : ℝ)⁻¹ • x = x
  simp

theorem act_comp (A : MatGroup E) {B : MatGroup E} {x : E} (hx : x ∈ domain B) :
    act A (act B x) = act (A * B) x := by
  change (denom A (act B x))⁻¹ • ((A : ProjectiveParam E) (act B x,1)).1 =
    (denom (A * B) x)⁻¹ • (((A * B : MatGroup E) : ProjectiveParam E) (x,1)).1
  rw [denom_comp A hx, lift_comp A hx, Prod.smul_fst, ← mul_smul,
    mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel₀ hx, mul_one]

theorem inv_mem {A : MatGroup E} {x : E} (hx : x ∈ domain A) :
    act A x ∈ domain A⁻¹ := by
  change denom A⁻¹ (act A x) ≠ 0
  rw [denom_comp _ hx, inv_mul_cancel, denom_one, mul_one]
  exact inv_ne_zero hx

theorem inv_act {A : MatGroup E} {x : E} (hx : x ∈ domain A) :
    act A⁻¹ (act A x) = x := by
  rw [act_comp _ hx, inv_mul_cancel, act_one, id_eq]

theorem injOn (A : MatGroup E) : InjOn (act A) (domain A) := by
  intro x hx y hy hxy
  exact (inv_act hx).symm.trans ((congrArg (act A⁻¹) hxy).trans (inv_act hy))

theorem image_domain (A : MatGroup E) : act A '' domain A = domain A⁻¹ := by
  apply Set.Subset.antisymm
  · exact Set.image_subset_iff.mpr (fun _ hx => inv_mem hx)
  · intro y hy
    exact ⟨act A⁻¹ y, by simpa using inv_mem hy, by simpa using inv_act hy⟩


/-- An invertible homogeneous matrix cannot have its entire affine chart at infinity. -/
theorem domain_nonempty (A : MatGroup E) : (domain A).Nonempty := by
  by_contra h
  have hz (x : E) : denom A x = 0 := by
    by_contra hne
    exact h ⟨x, hne⟩
  have he (v : E × ℝ) : ((A : ProjectiveParam E) v).2 = 0 := by
    have hv : v = (v.1,(1:ℝ)) + (v.2 - 1) • ((0:E),(1:ℝ)) := by
      ext <;> simp
    rw [hv, map_add, map_smul, Prod.snd_add, Prod.smul_snd]
    change denom A v.1 + (v.2 - 1) * denom A 0 = 0
    rw [hz, hz, mul_zero, add_zero]
  have hc := he (((A⁻¹ : MatGroup E) : ProjectiveParam E) (0,1))
  rw [← mul_apply_eq_comp, Units.mul_inv] at hc
  exact one_ne_zero (show (1 : ℝ) = 0 from hc)

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (μ : Measure E) [μ.IsAddHaarMeasure]

theorem domain_conull (A : MatGroup E) : ∀ᵐ x ∂μ, x ∈ domain A := by
  by_cases h : ∀ x, denom A x ≠ 0
  · exact Eventually.of_forall h
  push Not at h
  obtain ⟨z, hz⟩ := h
  let L := (ContinuousLinearMap.snd ℝ E ℝ).comp
    ((A : ProjectiveParam E).comp (ContinuousLinearMap.inl ℝ E ℝ))
  have he (x : E) : denom A x = L (x + -z) := by
    have hv : ((x + -z), (0:ℝ)) = (x,(1:ℝ)) - (z,(1:ℝ)) := by
      ext <;> simp [sub_eq_add_neg]
    change denom A x = ((A : ProjectiveParam E) ((x + -z),0)).2
    rw [hv, map_sub, Prod.snd_sub]
    change denom A x = denom A x - denom A z
    rw [hz, sub_zero]
  have hp : LinearMap.ker L.toLinearMap ≠ ⊤ := by
    obtain ⟨x, hx⟩ := domain_nonempty A
    intro ht
    apply hx
    rw [he]
    exact (show x + -z ∈ LinearMap.ker L.toLinearMap from ht.symm ▸ Submodule.mem_top)
  have ee : {x | x ∉ domain A} =
      (fun x => x + -z) ⁻¹' (LinearMap.ker L.toLinearMap : Set E) := by
    ext x
    change (¬denom A x ≠ 0) ↔ L (x + -z) = 0
    rw [not_not, he]
  rw [ae_iff, ee, measure_preimage_add_right]
  exact μ.addHaar_submodule _ hp

theorem act_ae (A : MatGroup E) {p : E → Prop} (hp : ∀ᵐ y ∂μ, p y) :
    ∀ᵐ x ∂μ, p (act A x) := by
  have hf : DifferentiableOn ℝ (act A⁻¹) (domain A⁻¹ ∩ {y | ¬p y}) :=
    fun _ hx => ((smoothAt hx.1).differentiableAt (by simp)).differentiableWithinAt
  have hn := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero μ hf
    (measure_mono_null inter_subset_right (ae_iff.mp hp))
  have ho : ∀ᵐ x ∂μ, x ∉ act A⁻¹ '' (domain A⁻¹ ∩ {y | ¬p y}) := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using hn
  filter_upwards [domain_conull μ A, ho] with x hx hout
  by_contra h
  exact hout ⟨act A x, ⟨inv_mem hx, h⟩, inv_act hx⟩


def halfJac (A : MatGroup E) (x : E) : ℝ := Real.sqrt |(fderiv ℝ (act A) x).det|

def pull (A : MatGroup E) (f : E → ℝ) (x : E) : ℝ := halfJac A x * f (act A x)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem pull_sq (A : MatGroup E) (f : E → ℝ) (x : E) :
    pull A f x ^ 2 = |(fderiv ℝ (act A) x).det| • (f (act A x)) ^ 2 := by
  rw [pull, halfJac, mul_pow, Real.sq_sqrt (abs_nonneg _), smul_eq_mul]

theorem pull_measurable (A : MatGroup E) (f : Lp ℝ 2 μ) :
    AEStronglyMeasurable (pull A f) μ := by
  have hact : ContinuousOn (act A) (domain A) :=
    fun _ hx => (smoothAt hx).continuousAt.continuousWithinAt
  have hJ : ContinuousOn (halfJac A) (domain A) := by
    intro x hx
    have hd := (smoothAt hx).continuousAt_fderiv (by simp)
    exact (ContinuousLinearMap.continuous_det.continuousAt.comp hd).abs.sqrt.continuousWithinAt
  have hp : AEMeasurable (act A) μ := by
    have hh := hact.aemeasurable (μ := μ) (domain_open A).measurableSet
    rwa [Measure.restrict_eq_self_of_ae_mem (domain_conull μ A)] at hh
  have hm := hJ.aestronglyMeasurable (μ := μ) (domain_open A).measurableSet
  rw [Measure.restrict_eq_self_of_ae_mem (domain_conull μ A)] at hm
  exact hm.mul (((Lp.stronglyMeasurable f).measurable.comp_aemeasurable hp).aestronglyMeasurable)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem deriv_within (A : MatGroup E) : ∀ x ∈ domain A,
    HasFDerivWithinAt (act A) (fderiv ℝ (act A) x) (domain A) x :=
  fun _ hx => ((smoothAt hx).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt

theorem pull_mem (A : MatGroup E) (f : Lp ℝ 2 μ) :
    MemLp (pull A f) 2 μ := by
  apply (memLp_two_iff_integrable_sq (pull_measurable μ A f)).mpr
  have he := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul μ (domain_open A).measurableSet
    (deriv_within A) (injOn A) (fun x => f x ^ 2)
  rw [image_domain, IntegrableOn, IntegrableOn,
    Measure.restrict_eq_self_of_ae_mem (domain_conull μ A⁻¹),
    Measure.restrict_eq_self_of_ae_mem (domain_conull μ A)] at he
  simp only [pull_sq]
  exact he.mp (Lp.memLp f).integrable_sq

theorem pull_integral (A : MatGroup E) (f : E → ℝ) :
    (∫ y, pull A f y ^ 2 ∂μ) = ∫ x, f x ^ 2 ∂μ := by
  have he := integral_image_eq_integral_abs_det_fderiv_smul μ (domain_open A).measurableSet
    (deriv_within A) (injOn A) (fun x => f x ^ 2)
  rw [image_domain, Measure.restrict_eq_self_of_ae_mem (domain_conull μ A⁻¹),
    Measure.restrict_eq_self_of_ae_mem (domain_conull μ A)] at he
  simp only [pull_sq]
  exact he.symm


omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem halfJac_comp {A B : MatGroup E} {x : E} (hx : x ∈ domain B)
    (hy : act B x ∈ domain A) :
    halfJac (A * B) x = halfJac A (act B x) * halfJac B x := by
  have he : act (A * B) =ᶠ[𝓝 x] act A ∘ act B :=
    ((domain_open B).eventually_mem hx).mono (fun _ h => (act_comp A h).symm)
  have hd : (fderiv ℝ (act A ∘ act B) x).det =
      (fderiv ℝ (act A) (act B x)).det * (fderiv ℝ (act B) x).det := by
    rw [fderiv_comp x ((smoothAt hy).differentiableAt (by simp))
      ((smoothAt hx).differentiableAt (by simp))]
    exact LinearMap.det_comp _ _
  rw [halfJac, he.fderiv_eq, hd, abs_mul, Real.sqrt_mul (abs_nonneg _)]
  rfl

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem pull_comp {A B : MatGroup E} {x : E} (hx : x ∈ domain B)
    (hy : act B x ∈ domain A) (f : E → ℝ) :
    pull (A*B) f x = pull B (pull A f) x := by
  rw [pull, halfJac_comp hx hy, ← act_comp A hx, pull, pull]
  ring

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem pull_one (f : E → ℝ) (x : E) : pull (1 : MatGroup E) f x = f x := by
  rw [pull, halfJac, act_one, id_eq, fderiv_id,
    show (ContinuousLinearMap.id ℝ E).det = 1 from LinearMap.det_id,
    abs_one, Real.sqrt_one, one_mul]

def vec (A : MatGroup E) (f : Lp ℝ 2 μ) : Lp ℝ 2 μ := (pull_mem μ A f).toLp _

theorem vec_ae (A : MatGroup E) (f : Lp ℝ 2 μ) :
    (vec μ A f : E → ℝ) =ᵐ[μ] pull A f :=
  (pull_mem μ A f).coeFn_toLp

theorem vec_norm (A : MatGroup E) (f : Lp ℝ 2 μ) : ‖vec μ A f‖ = ‖f‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [l2_norm_square, l2_norm_square, ← pull_integral μ A f]
  apply integral_congr_ae
  filter_upwards [vec_ae μ A f] with x hx
  exact congrArg (fun t : ℝ => t ^ 2) hx


def pullLI (A : MatGroup E) : Lp ℝ 2 μ →ₗᵢ[ℝ] Lp ℝ 2 μ where
  toFun := vec μ A
  norm_map' := vec_norm μ A
  map_add' f g := by
    apply Lp.ext
    filter_upwards [vec_ae μ A (f+g), vec_ae μ A f, vec_ae μ A g,
      act_ae μ A (Lp.coeFn_add f g), Lp.coeFn_add (vec μ A f) (vec μ A g)]
      with x hx hf hg hfg ho
    simp only [ho, hx, pull, hfg, Pi.add_apply, hf, hg, mul_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [vec_ae μ A (c • f), vec_ae μ A f,
      act_ae μ A (Lp.coeFn_smul c f), Lp.coeFn_smul c (vec μ A f)] with x hx hf hcf ho
    simp only [RingHom.id_apply, ho, hx, pull, hcf, Pi.smul_apply, hf, smul_eq_mul,
      mul_left_comm]

/-- The action is by inverse pullback. -/
def representation : MatGroup E →* (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) where
  toFun A := (pullLI μ A⁻¹).toContinuousLinearMap
  map_one' := by
    rw [inv_one]
    apply ContinuousLinearMap.ext
    intro f
    change vec μ 1 f = f
    exact Lp.ext ((vec_ae μ _ f).mono fun x hx => hx.trans (pull_one f x))
  map_mul' A B := by
    rw [mul_inv_rev]
    apply ContinuousLinearMap.ext
    intro f
    change vec μ (B⁻¹ * A⁻¹) f = vec μ A⁻¹ (vec μ B⁻¹ f)
    apply Lp.ext
    filter_upwards [vec_ae μ (B⁻¹ * A⁻¹) f, vec_ae μ A⁻¹ (vec μ B⁻¹ f),
      act_ae μ A⁻¹ (vec_ae μ B⁻¹ f), domain_conull μ A⁻¹,
      act_ae μ A⁻¹ (domain_conull μ B⁻¹)] with x hx hy hz h1 h2
    rw [hx, hy, pull_comp h1 h2]
    simp only [pull, hz]


theorem representation_spec (A : MatGroup E) (f : Lp ℝ 2 μ) :
    (representation μ A f : E → ℝ) =ᵐ[μ] pull A⁻¹ f :=
  vec_ae μ A⁻¹ f

theorem representation_norm (A : MatGroup E) (f : Lp ℝ 2 μ) :
    ‖representation μ A f‖ = ‖f‖ :=
  vec_norm μ A⁻¹ f

omit [MeasurableSpace E] [BorelSpace E] in
theorem small_moves : ∀ᶠ A : MatGroup E in 𝓝 1,
    MapsTo (act A) (Metric.closedBall 0 2) (Metric.ball 0 3) := by
  have h : Tendsto (fun A : MatGroup E => (A : ProjectiveParam E)) (𝓝 1) (𝓝 1) :=
    Units.continuous_val.continuousAt
  filter_upwards [h.eventually (projective_cutoff 0 zero_lt_one)] with A ha
  obtain ⟨g, hg, he⟩ := ha
  intro x hx
  rw [mem_closedBall_zero_iff] at hx
  rw [mem_ball_zero_iff, act, ← he x (hx.trans (by norm_num))]
  exact (norm_le_norm_sub_add (g.symm x) x).trans_lt (by linarith [hg.inverse_moves x])

theorem chart_formula : ∀ᶠ A : MatGroup E in 𝓝 1, ∀ f : Lp ℝ 2 μ, LocalInput f →
    (representation μ A f : E → ℝ) =ᵐ[μ] chartPull (A⁻¹ : MatGroup E) f := by
  filter_upwards [small_moves (E := E)] with A ha
  intro f hf
  filter_upwards [representation_spec μ A f, domain_conull μ A⁻¹, act_ae μ A⁻¹ hf] with y hy hd hs
  rw [hy, chartPull]
  by_cases hm : y ∈ Metric.ball (0 : E) 3
  · rw [Set.indicator_of_mem hm]
    rfl
  · have ho : act A⁻¹ y ∉ Metric.closedBall (0 : E) 2 := by
      intro hx
      apply hm
      have hxy := ha hx
      rw [← show act A (act A⁻¹ y) = y by simpa using inv_act hd]
      exact hxy
    rw [Set.indicator_of_notMem hm, pull, hs ho, mul_zero]

/-- The affine lift of the representation uses identity contractions because
the hyperplane at infinity is null and the representation is already in
Lebesgue half-density coordinates. -/
def affineChart : AffineChart μ (representation μ) where
  matrix A := (A⁻¹ : MatGroup E)
  near := by
    have h : Continuous (fun A : MatGroup E => ((A⁻¹ : MatGroup E) : ProjectiveParam E)) :=
      Units.continuous_val.comp continuous_inv
    simpa using (h.continuousAt (x := 1)).tendsto
  into := ContinuousLinearMap.id ℝ _
  out := ContinuousLinearMap.id ℝ _
  into_bound := ContinuousLinearMap.norm_id_le
  out_bound := ContinuousLinearMap.norm_id_le
  formula := chart_formula μ

end MatGroup
end Critical.Spectral

