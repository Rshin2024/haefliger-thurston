import FactorAverage
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Quadratic energy of continuous averages

The averaging measure may be any probability measure on a compact
parameter space. The family has a common compact spatial support.
-/

noncomputable section
namespace HaefligerThurston.Factor.Mean
open MeasureTheory Set

variable {X Ω E : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Ω] [CompactSpace Ω] [SecondCountableTopology Ω] [T2Space Ω]
  [MeasurableSpace Ω] [BorelSpace Ω]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  (μ : Measure X) [μ.IsAddHaarMeasure] (ν : Measure Ω) [IsProbabilityMeasure ν]

omit [SecondCountableTopology Ω] [T2Space Ω] in
lemma jensen (f : Ω → E) (hf : Continuous f) :
    ‖∫ w, f w ∂ν‖^2 ≤ ∫ w, ‖f w‖^2 ∂ν := by
  have hg : ConvexOn ℝ univ (fun y : E => ‖y‖^2) := by
    simpa only [Pi.pow_def] using (convexOn_norm (E := E) convex_univ).pow
      (fun _ _ => norm_nonneg _) 2
  exact hg.map_integral_le (by fun_prop) isClosed_univ
    (Filter.Eventually.of_forall fun _ => mem_univ _)
    (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _))

omit [MeasurableSpace X] [BorelSpace X] [T2Space Ω] [CompleteSpace E] in
lemma continuous_average {F : X → Ω → E} (hf : Continuous (Function.uncurry F)) :
    Continuous (fun x => ∫ w, F x w ∂ν) := by
  simpa only [setIntegral_univ] using
    (continuous_parametric_integral_of_continuous (μ := ν) hf isCompact_univ)

omit [NormedSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Ω] [CompactSpace Ω] [SecondCountableTopology Ω] [T2Space Ω] [BorelSpace Ω]
  [CompleteSpace E] [IsProbabilityMeasure ν] in
lemma compact_average {F : X → Ω → E} {K : Set X} (hk : IsCompact K)
    (hs : ∀ x ∉ K, ∀ w, F x w = 0) : HasCompactSupport (fun x => ∫ w, F x w ∂ν) := by
  apply HasCompactSupport.intro hk
  intro x hx
  simp [hs x hx]

theorem energy {F : X → Ω → E} {K : Set X} (hf : Continuous (Function.uncurry F))
    (hk : IsCompact K) (hs : ∀ x ∉ K, ∀ w, F x w = 0) :
    (∫ x, ‖∫ w, F x w ∂ν‖^2 ∂μ) ≤ ∫ w, (∫ x, ‖F x w‖^2 ∂μ) ∂ν := by
  let g := fun x w => ‖F x w‖^2
  have hc : Continuous (Function.uncurry g) := by
    change Continuous (fun z => ‖Function.uncurry F z‖^2)
    fun_prop
  have hkg : HasCompactSupport (Function.uncurry g) := by
    apply HasCompactSupport.intro (hk.prod (isCompact_univ (X := Ω)))
    rintro ⟨x,w⟩ hx
    have h : x ∉ K := fun h => hx ⟨h,mem_univ _⟩
    simp [Function.uncurry,g,hs x h]
  have hi := hc.integrable_of_hasCompactSupport (μ := μ.prod ν) hkg
  have ha : Continuous (fun x => ‖∫ w, F x w ∂ν‖^2) := by
    have hc' := continuous_average ν hf
    exact (show Continuous (fun x => ‖(fun z => ∫ w, F z w ∂ν) x‖^2) by fun_prop)
  have hka : HasCompactSupport (fun x => ‖∫ w, F x w ∂ν‖^2) :=
    (compact_average ν hk hs).comp_left (g := fun y => ‖y‖^2) (by simp)
  have hbound : (∫ x, ‖∫ w, F x w ∂ν‖^2 ∂μ) ≤ ∫ x, (∫ w, g x w ∂ν) ∂μ := by
    apply integral_mono (ha.integrable_of_hasCompactSupport hka) hi.integral_prod_left
    intro x
    exact jensen ν (F x) (hf.comp (continuous_const.prodMk continuous_id))
  exact hbound.trans_eq (integral_integral_swap hi)

end HaefligerThurston.Factor.Mean
