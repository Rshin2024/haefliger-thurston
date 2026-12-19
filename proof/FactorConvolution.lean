import FactorMean
import Mathlib.Tactic.Linarith

/-!
# Contractive high pass for actual compactly supported averages

Take translations by a continuous family s with probability law ν on a
compact parameter space. This includes a smooth mollifier carried by a
compact ball. Reflection replaces s by -s. Translation invariance and
Fubini give adjointness. Jensen gives contraction of the average.
-/

noncomputable section
namespace HaefligerThurston.Factor.Mean
open MeasureTheory Set
open scoped RealInnerProductSpace

variable {X Ω E : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Ω] [CompactSpace Ω] [SecondCountableTopology Ω] [T2Space Ω]
  [MeasurableSpace Ω] [BorelSpace Ω]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  (μ : Measure X) [μ.IsAddHaarMeasure] (ν : Measure Ω) [IsProbabilityMeasure ν]

def avg (s : Ω → X) (f : X → E) (x : X) := ∫ w, f (x + s w) ∂ν

variable {s : Ω → X} {f g : X → E}

omit [NormedSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology Ω] [T2Space Ω] [MeasurableSpace Ω] [BorelSpace Ω]
  [InnerProductSpace ℝ E] [CompleteSpace E] in
lemma common_support (hs : Continuous s) (hk : HasCompactSupport f) :
    ∃ K : Set X, IsCompact K ∧ ∀ x ∉ K, ∀ w, f (x+s w) = 0 := by
  let T := fun z : X × Ω => z.1 - s z.2
  refine ⟨T '' (tsupport f ×ˢ univ), (hk.isCompact.prod isCompact_univ).image
    (show Continuous T by unfold T; fun_prop), ?_⟩
  intro x hx w
  by_contra hn
  exact hx ⟨(x+s w,w), ⟨subset_tsupport f hn, mem_univ _⟩, add_sub_cancel_right ..⟩

omit [MeasurableSpace X] [BorelSpace X] [T2Space Ω] [CompleteSpace E] in
lemma avg_cont (hs : Continuous s) (hf : Continuous f) : Continuous (avg ν s f) := by
  unfold avg
  apply continuous_average
  unfold Function.uncurry
  fun_prop

omit [NormedSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology Ω] [T2Space Ω] [BorelSpace Ω]
  [CompleteSpace E] [IsProbabilityMeasure ν] in
lemma avg_compact (hs : Continuous s) (hk : HasCompactSupport f) :
    HasCompactSupport (avg ν s f) := by
  obtain ⟨K,hK,h⟩ := common_support hs hk
  exact compact_average ν hK h

lemma avg_sq (hs : Continuous s) (hf : Continuous f) (hk : HasCompactSupport f) :
    (∫ x, ‖avg ν s f x‖^2 ∂μ) ≤ ∫ x, ‖f x‖^2 ∂μ := by
  obtain ⟨K,hK,h⟩ := common_support hs hk
  have hc : Continuous (Function.uncurry (fun x w => f (x+s w))) := by
    unfold Function.uncurry; fun_prop
  have he := energy μ ν hc hK h
  have ht (w : Ω) : (∫ x, ‖f (x+s w)‖^2 ∂μ) = ∫ x, ‖f x‖^2 ∂μ :=
    integral_add_right_eq_self (fun x => ‖f x‖^2) (s w)
  simp only [ht, integral_const, probReal_univ, one_smul] at he
  exact he

lemma pair_avg (hs : Continuous s) (hf : Continuous f) (hk : HasCompactSupport f)
    (hg : Continuous g) :
    (∫ x, ⟪f x, avg ν s g x⟫ ∂μ) = ∫ w, (∫ x, ⟪f x,g (x+s w)⟫ ∂μ) ∂ν := by
  let F := fun x w => ⟪f x,g (x+s w)⟫
  have hc : Continuous (Function.uncurry F) := by
    unfold F Function.uncurry; fun_prop
  have hK : HasCompactSupport (Function.uncurry F) := by
    apply HasCompactSupport.intro (hk.isCompact.prod (isCompact_univ (X := Ω)))
    rintro ⟨x,w⟩ hx
    have h : f x = 0 := by
      by_contra hn
      exact hx ⟨subset_tsupport f hn,mem_univ _⟩
    simp [Function.uncurry,F,h]
  have hswap := integral_integral_swap (hc.integrable_of_hasCompactSupport
    (μ := μ.prod ν) hK)
  apply Eq.trans _ hswap
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  have hcg : Continuous (fun w => g (x+s w)) := by fun_prop
  exact (integral_inner (𝕜 := ℝ) (hcg.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) (f x)).symm

lemma avg_adjoint (hs : Continuous s) (hf : Continuous f) (hk : HasCompactSupport f)
    (hg : Continuous g) (hl : HasCompactSupport g) :
    (∫ x, ⟪f x, avg ν (-s) g x⟫ ∂μ) = ∫ x, ⟪g x,avg ν s f x⟫ ∂μ := by
  rw [pair_avg μ ν hs.neg hf hk hg, pair_avg μ ν hs hg hl hf]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro w
  have h := integral_add_right_eq_self (μ := μ) (fun x => ⟪f x,g (x+(-s) w)⟫) (s w)
  simp only [Pi.neg_apply, add_neg_cancel_right] at h
  exact h.symm.trans (integral_congr_ae
    (Filter.Eventually.of_forall (fun x => real_inner_comm _ _)))

/-- Homogeneous L² contraction with a nonnegative surplus term. -/
theorem reflected_high_pass (hs : Continuous s) (hf : Continuous f) (hk : HasCompactSupport f) :
    (∫ x, ‖f x - avg ν (-s) (avg ν s f) x‖^2 ∂μ) +
      (∫ x, ‖avg ν s f x‖^2 ∂μ) ≤ ∫ x, ‖f x‖^2 ∂μ := by
  let g := avg ν s f
  let p := avg ν (-s) g
  have hg : Continuous g := avg_cont ν hs hf
  have hkg : HasCompactSupport g := avg_compact ν hs hk
  have hp : Continuous p := avg_cont ν hs.neg hg
  have hkp : HasCompactSupport p := avg_compact ν hs.neg hkg
  have hfi : Integrable (fun x => ‖f x‖^2) μ :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (hk.comp_left (g := fun y => ‖y‖^2) (by simp))
  have hpi : Integrable (fun x => ‖p x‖^2) μ :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (hkp.comp_left (g := fun y => ‖y‖^2) (by simp))
  have hfp : Integrable (fun x => ⟪f x,p x⟫) μ := by
    apply Continuous.integrable_of_hasCompactSupport (by fun_prop)
    apply HasCompactSupport.intro hk.isCompact
    intro x hx
    have hz : f x = 0 := by
      by_contra hn
      exact hx (subset_tsupport f hn)
    simp [hz]
  have hadj : (∫ x, ⟪f x,p x⟫ ∂μ) = ∫ x, ‖g x‖^2 ∂μ := by
    apply (avg_adjoint μ ν hs hf hk hg hkg).trans
    exact integral_congr_ae (Filter.Eventually.of_forall (fun x => real_inner_self_eq_norm_sq (g x)))
  have hcost : (∫ x, ‖p x‖^2 ∂μ) ≤ ∫ x, ‖g x‖^2 ∂μ := avg_sq μ ν hs.neg hg hkg
  change (∫ x, ‖f x-p x‖^2 ∂μ) + (∫ x, ‖g x‖^2 ∂μ) ≤ _
  simp_rw [norm_sub_sq_real]
  have hd : Integrable (fun x => ‖f x‖^2 - 2*⟪f x,p x⟫) μ := hfi.sub (hfp.const_mul 2)
  rw [integral_add hd hpi, integral_sub hfi (hfp.const_mul 2),
    integral_const_mul, hadj]
  linarith only [hcost]

end HaefligerThurston.Factor.Mean
