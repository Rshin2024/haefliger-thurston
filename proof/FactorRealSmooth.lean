import FactorRealFiniteAction

/-!
# One continuous choice of the low pass at every scale

The same normalized kernel works at every scale and for every input.
The three ordered homogeneous bounds are retained, together with
continuity of each spatial evaluation as a function of the input jet.
-/

noncomputable section
namespace HaefligerThurston.Factor.Concrete
open MeasureTheory Set Metric Coordinates Geometry.Data Mean Jets
open scoped ContDiff NNReal

section Average

variable {Ω E X : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
  [MeasurableSpace Ω] [BorelSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]

lemma integral_continuous (F : X → Ω → E) (h : Continuous (Function.uncurry F)) :
    Continuous (fun x => ∫ w, F x w ∂ν) := by
  let v : X → C(Ω,E) := fun x => ⟨F x,h.comp (continuous_const.prodMk continuous_id)⟩
  have hv : Continuous v := ContinuousMap.continuous_of_continuous_uncurry _ h
  let G := fun f : C(Ω,E) => ∫ w, f w ∂ν
  have hi (f : C(Ω,E)) : Integrable f ν :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hG : LipschitzWith 1 G := by
    apply LipschitzWith.of_dist_le_mul
    intro f g
    unfold G
    rw [dist_eq_norm,dist_eq_norm,NNReal.coe_one,one_mul,← integral_sub (hi f) (hi g)]
    have he := norm_integral_le_of_norm_le_const (μ:=ν) (f:=fun x => f x - g x)
      (C:=‖f-g‖) (Filter.Eventually.of_forall fun x => (f-g).norm_coe_le_norm x)
    simpa only [probReal_univ,mul_one] using he
  exact hG.continuous.comp hv

end Average

variable {I : Type} [Fintype I] [DecidableEq I] (μ : Measure (Space I)) [μ.IsAddHaarMeasure]

structure Smoothing (N : ℝ) (C : ℕ → ℝ) where
  p : Jet I → Space I → Space I
  smooth : ∀ h, ContDiff ℝ ∞ (p h)
  support : ∀ h x, 1+1/N < ‖x‖ → p h x = 0
  continuous : ∀ x, Continuous (fun h => p h x)
  sharp : ∀ h r, orderNorm μ r (field h - p h) ≤ orderNorm μ r (field h)
  lower : ∀ h r, orderNorm μ r (field h - p h) ≤ 2/N * orderNorm μ (r+1) (field h)
  gain : ∀ h r j, orderNorm μ (r+j) (p h) ≤ C j * N^j * orderNorm μ r (field h)

section
variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω] [SecondCountableTopology Ω]
  [MeasurableSpace Ω] [BorelSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]

omit [DecidableEq I] in
lemma smooth_continuous {s : Ω → Space I} (hs : Continuous s) (x : Space I) :
    Continuous (fun h : Jet I => (read I) (avg ν (-s) (avg ν s (h.val 0)) x)) := by
  let d := fun p : Ω × Ω => x + ((-s) p.1 + s p.2)
  let F := fun (h : Jet I) p => h.val 0 (d p)
  have hd : Continuous d := by unfold d; fun_prop
  have h₀ : Continuous (fun h : Jet I => h.val 0) :=
    (continuous_apply 0).comp continuous_subtype_val
  have hf : Continuous (Function.uncurry F) :=
    (h₀.comp continuous_fst).eval (hd.comp continuous_snd)
  have e (h : Jet I) : avg ν (-s) (avg ν s (h.val 0)) x = ∫ p, F h p ∂ν.prod ν := by
    rw [avg_comp ν hs.neg hs (h.val 0).continuous]
    rfl
  simp_rw [e]
  exact (read I).continuous.comp (integral_continuous (ν.prod ν) F hf)

end

theorem smoothing_exists :
    ∃ C : ℕ → ℝ, (∀ j, 0 ≤ C j) ∧ ∀ N : ℝ, 0 < N → Nonempty (Smoothing μ N C) := by
  obtain ⟨ρ,hρ,hρ₀,hρk,hm⟩ := mollifier μ
  let ν := Kernel.law μ ρ
  have : IsProbabilityMeasure ν := Kernel.law_probability μ hρ.continuous hρ₀ hρk hm
  have hB := isCompact_closedBall (0:Space I) 1
  let c := fun t => Real.sqrt (Kernel.kernelCost μ (Kernel.transfer t ρ))
  let W := fun j => ∑ u : Fin j → I, c (dirs (axis I) j u)^2
  have hw (j) : 0 ≤ W j := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨fun j => Real.sqrt (W j),fun _ => Real.sqrt_nonneg _,?_⟩
  intro N hn
  let s := Kernel.displacement (X := Space I) N
  have hs : Continuous s := by unfold s Kernel.displacement; fun_prop
  choose p _ hp using fun h : Jet I => smooth_average ν μ hB subset_rfl h hs hn
    (Kernel.displacement_bound hn)
  have eq (h : Jet I) (k : ℕ) :
      orderNorm μ k (field h - field (p h)) =
      Real.sqrt (∫ x, ‖h.val k x - (p h).val k x‖^2 ∂μ) := by
    rw [orderNorm,components_sub (field_smooth h) (field_smooth (p h)),recover_components,
      recover_components]
    rfl
  refine ⟨⟨fun h => field (p h),fun h => field_smooth _,?_,?_,?_,?_,?_⟩⟩
  · intro h x hx
    exact field_supported (p h) x (by simpa [mem_closedBall_zero_iff] using hx)
  · intro x
    have he (h : Jet I) : field (p h) x = (read I) (avg ν (-s) (avg ν s (h.val 0)) x) := by
      rw [field,(hp h 0).1]
    simp_rw [he]
    exact smooth_continuous ν hs x
  · intro h r
    rw [eq,orderNorm_field μ hB]
    exact Real.sqrt_le_iff.mpr ⟨apply_nonneg _ _,(hp h r).2.1⟩
  · intro h r
    rw [eq,orderNorm_field μ hB]
    apply (hp h r).2.2.trans
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_of_le_one_right (by norm_num) (curry_le I r)) hn.le)
      (apply_nonneg _ _)
  · intro h r j
    rw [orderNorm_field μ (isCompact_closedBall _ _),orderNorm_field μ hB]
    have hh := apply_nonneg (homogeneous μ (D:=curry I) hB r) h
    apply (sq_le_sq₀ (apply_nonneg _ _) (by positivity)).mp
    rw [← ordered_integral μ (ordered I),mul_pow,mul_pow,Real.sq_sqrt (hw _)]
    unfold W
    rw [Finset.sum_mul,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro u _
    have ht := average_gain μ hρ hρ₀ hρk hm hB h hn r (dirs (axis I) j u)
    rw [dirs_length] at ht
    have hq := pow_le_pow_left₀ (Real.sqrt_nonneg _) ht 2
    rw [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),mul_pow,mul_pow] at hq
    rw [(hp h r).1]
    exact hq

end HaefligerThurston.Factor.Concrete
