import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
Estimate (9) for one scalar dual test.

We approximate on the compact support in L¹ and bound the error using the
top uniform seminorm. This avoids imposing any higher regularity on the top jet.
-/
noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace ENNReal ContDiff

namespace Critical.Average

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The restrictions of global C¹ test functions suffice on every compact set. -/
private def tests (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Subalgebra ℝ C(E, ℝ) where
  carrier := {f | ContDiff ℝ 1 (fun x => f x)}
  algebraMap_mem' r := by
    change ContDiff ℝ 1 (fun _ : E => r)
    exact contDiff_const
  add_mem' {f g} hf hg := by
    change ContDiff ℝ 1 (⇑f) at hf
    change ContDiff ℝ 1 (⇑g) at hg
    exact hf.add hg
  mul_mem' {f g} hf hg := by
    change ContDiff ℝ 1 (⇑f) at hf
    change ContDiff ℝ 1 (⇑g) at hg
    exact hf.mul hg

private lemma separate : (tests E).SeparatesPoints := by
  intro x y h
  obtain ⟨ℓ, hℓ⟩ := SeparatingDual.exists_separating_of_ne (R := ℝ) h
  exact ⟨ℓ, ⟨⟨ℓ, ℓ.continuous⟩, show ContDiff ℝ 1 (⇑ℓ) from ℓ.contDiff, rfl⟩, hℓ⟩

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {K : Set E}

/-- A localized L¹ approximation by a continuously differentiable test. -/
theorem approxTest (hK : IsCompact K) (ψ : Lp ℝ 2 μ) {γ : ℝ} (hγ : 0 < γ) :
    ∃ φ : E → ℝ, ContDiff ℝ 1 φ ∧ ∫ x in K, ‖ψ x - φ x‖ ∂μ ≤ γ := by
  have hi : Integrable (fun x => ψ x) (μ.restrict K) :=
    ((Lp.memLp ψ).locallyIntegrable (by norm_num)).integrableOn_isCompact hK
  have : (μ.restrict K).WeaklyRegular :=
    Measure.WeaklyRegular.restrict_of_measure_ne_top hK.measure_lt_top.ne
  obtain ⟨g, hg, hgi⟩ := hi.exists_boundedContinuous_integral_sub_le (half_pos hγ)
  have hm : 0 ≤ μ.real K := measureReal_nonneg
  let η := γ / 2 / (μ.real K + 1)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨φ, hφ, he⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
      (separate (E := E)) ⟨g, g.continuous⟩ hK hη
  refine ⟨φ, hφ, ?_⟩
  have hφi : Integrable (fun x => φ x) (μ.restrict K) :=
    φ.continuous.continuousOn.integrableOn_compact hK
  have hηi : Integrable (fun _ : E => η) (μ.restrict K) :=
    integrableOn_const hK.measure_lt_top.ne
  have hηm : μ.real K * η ≤ γ / 2 := by
    calc
      _ ≤ (μ.real K + 1) * η := mul_le_mul_of_nonneg_right (by linarith) hη.le
      _ = _ := by unfold η; rw [mul_div_cancel₀ _ (by positivity)]
  calc
    _ ≤ ∫ x in K, ‖ψ x - g x‖ + η ∂μ := by
      refine integral_mono_ae (hi.sub hφi).norm ((hi.sub hgi).norm.add hηi) ?_
      filter_upwards [ae_restrict_mem (μ := μ) hK.measurableSet] with x hx
      have hh : ‖g x - φ x‖ ≤ η := by rw [norm_sub_rev]; exact (he x hx).le
      exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add_right hh _)
    _ = (∫ x in K, ‖ψ x - g x‖ ∂μ) + μ.real K * η := by
      have hj : Integrable (fun x => ‖ψ x - g x‖) (μ.restrict K) := (hi.sub hgi).norm
      rw [integral_add hj hηi, setIntegral_const, smul_eq_mul]
    _ ≤ γ := by linarith only [hg, hηm]

omit [NormedSpace ℝ E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- Sup norm control on a compact support implies an L² bound with an explicit factor. -/
theorem norm_of_supported (hK : IsCompact K) {z : Lp ℝ 2 μ} {q : E → ℝ}
    (hz : (z : E → ℝ) =ᵐ[μ] q) (hs : ∀ x ∉ K, q x = 0)
    {a : ℝ} (ha : 0 ≤ a) (hq : ∀ x, ‖q x‖ ≤ a) :
    ‖z‖ ≤ Real.sqrt (μ.real K) * a := by
  have hm : 0 ≤ μ.real K := measureReal_nonneg
  have e : ‖z‖^2 = ∫ x in K, q x * q x ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def,
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by rw [hs x hx, zero_mul])]
    apply integral_congr_ae
    filter_upwards [hz] with x hx
    rw [hx, Real.inner_apply]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt hm]
  calc
    ‖z‖^2 = ‖∫ x in K, q x * q x ∂μ‖ := by rw [← e, Real.norm_of_nonneg (sq_nonneg _)]
    _ ≤ a^2 * μ.real K := by
      refine norm_setIntegral_le_of_norm_le_const hK.measure_lt_top ?_
      intro x _
      rw [norm_mul, ← sq]
      exact pow_le_pow_left₀ (norm_nonneg _) (hq x) 2
    _ = _ := mul_comm _ _


/-- Compact support lets us transfer one derivative to a C¹ test. -/
theorem test_by_parts (hK : IsCompact K) {φ v : E → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hv : ContDiff ℝ 1 v)
    (hs : ∀ x ∉ K, v x = 0) (d : E) :
    ∫ x in K, φ x * (fderiv ℝ v x) d ∂μ =
      -∫ x in K, (fderiv ℝ φ x) d * v x ∂μ := by
  have ht : tsupport v ⊆ K := closure_minimal
    (fun x hx => by by_contra h; exact hx (hs x h)) hK.isClosed
  have hc : HasCompactSupport v := HasCompactSupport.of_support_subset_isCompact hK
    (fun x hx => by by_contra h; exact hx (hs x h))
  have hd : HasCompactSupport (fun x => fderiv ℝ v x d) :=
    (hc.fderiv ℝ).comp_left (g := fun L : E →L[ℝ] ℝ => L d) rfl
  have hi : Integrable (fun x => fderiv ℝ φ x d * v x) μ :=
    (((hφ.continuous_fderiv (by simp)).eval_const d).mul hv.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_left hc)
  have hj : Integrable (fun x => φ x * fderiv ℝ v x d) μ :=
    (hφ.continuous.mul ((hv.continuous_fderiv (by simp)).eval_const d)).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_left hd)
  have hl : Integrable (fun x => φ x * v x) μ :=
    (hφ.continuous.mul hv.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_left hc)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      rw [fderiv_of_notMem_tsupport ℝ (mt (@ht x) hx)]; simp),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by rw [hs x hx, mul_zero])]
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hi hj hl
    (fun x _ => hφ.differentiable (by simp) x) (fun x _ => hv.differentiable (by simp) x)

/-- One fixed L² test applied to a highest derivative, uniform over all
unit directions. Here a controls the highest jet and b its primitive. -/
theorem weak_deriv (hK : IsCompact K) (ψ : Lp ℝ 2 μ) {γ : ℝ} (hγ : 0 < γ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : Lp ℝ 2 μ) (v : E → ℝ) (d : E) (a b : ℝ),
      0 ≤ a → 0 ≤ b → ‖d‖ ≤ 1 → ContDiff ℝ 1 v → (∀ x ∉ K, v x = 0) →
      (z : E → ℝ) =ᵐ[μ] (fun x => fderiv ℝ v x d) →
      (∀ x, ‖fderiv ℝ v x d‖ ≤ a) → (∀ x, ‖v x‖ ≤ b) →
      ‖⟪ψ, z⟫_ℝ‖ ≤ γ * a + C * b := by
  obtain ⟨φ, hφ, he⟩ := approxTest hK ψ hγ
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    (hφ.continuous_fderiv (by simp)).continuousOn
  have hm : 0 ≤ μ.real K := measureReal_nonneg
  refine ⟨max M 0 * μ.real K, mul_nonneg (le_max_right _ _) hm, ?_⟩
  intro z v d a b ha hb hd hv hs hz htop hlow
  let q := fun x => fderiv ℝ v x d
  have hq : Continuous q := (hv.continuous_fderiv (by simp)).eval_const d
  have ht : tsupport v ⊆ K := closure_minimal
    (fun x hx => by by_contra h; exact hx (hs x h)) hK.isClosed
  have hψ : IntegrableOn (fun x => ψ x) K μ :=
    ((Lp.memLp ψ).locallyIntegrable (by norm_num)).integrableOn_isCompact hK
  have hφi : IntegrableOn φ K μ := hφ.continuous.continuousOn.integrableOn_compact hK
  have hi : Integrable (fun x => ψ x - φ x) (μ.restrict K) := hψ.sub hφi
  have hj : Integrable (fun x => (ψ x - φ x) * q x) (μ.restrict K) :=
    (hψ.sub hφi).mul_continuousOn hq.continuousOn hK
  have hl : Integrable (fun x => φ x * q x) (μ.restrict K) :=
    hφi.mul_continuousOn hq.continuousOn hK
  have eq : ⟪ψ, z⟫_ℝ =
      (∫ x in K, (ψ x - φ x) * q x ∂μ) + ∫ x in K, φ x * q x ∂μ := by
    rw [L2.inner_def, ← integral_add hj hl]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      have : q x = 0 := by unfold q; rw [fderiv_of_notMem_tsupport ℝ (mt (@ht x) hx)]; rfl
      simp [this])]
    apply integral_congr_ae
    filter_upwards [hz] with x hx
    change z x = q x at hx
    rw [Real.inner_apply, hx]
    ring
  have herr : ‖∫ x in K, (ψ x - φ x) * q x ∂μ‖ ≤ γ * a := by
    calc
      _ ≤ ∫ x in K, ‖(ψ x - φ x) * q x‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ x in K, ‖ψ x - φ x‖ * a ∂μ := by
        refine integral_mono hj.norm (hi.norm.mul_const a) fun x => ?_
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (htop x) (norm_nonneg _)
      _ ≤ _ := by rw [integral_mul_const]; exact mul_le_mul_of_nonneg_right he ha
  have hmain : ‖∫ x in K, φ x * q x ∂μ‖ ≤ max M 0 * μ.real K * b := by
    unfold q
    rw [test_by_parts hK hφ hv hs d, norm_neg, mul_right_comm (max M 0) _ b]
    refine norm_setIntegral_le_of_norm_le_const hK.measure_lt_top ?_
    intro x hx
    have hder : ‖fderiv ℝ φ x d‖ ≤ max M 0 := by
      calc
        _ ≤ ‖fderiv ℝ φ x‖ * ‖d‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖fderiv ℝ φ x‖ * 1 := mul_le_mul_of_nonneg_left hd (norm_nonneg _)
        _ ≤ _ := by rw [mul_one]; exact (hM x hx).trans (le_max_left _ _)
    rw [norm_mul]
    exact mul_le_mul hder (hlow x) (norm_nonneg _) (le_max_right _ _)
  rw [eq]
  exact (norm_add_le _ _).trans (add_le_add herr hmain)

end Critical.Average
