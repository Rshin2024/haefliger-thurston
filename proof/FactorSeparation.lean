import FactorLaw
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Frequency separation for a fixed normalized compact mollifier

This constructs one smoothing operation with the support bound,
constant-one high-pass estimate, inverse-frequency gain, and the high
derivative estimates for every ordered list of directions.
-/

noncomputable section
namespace HaefligerThurston.Factor
open MeasureTheory Set Metric Mean Kernel
open scoped ContDiff

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [μ.IsAddHaarMeasure]

theorem mollifier :
    ∃ ρ : X → ℝ, ContDiff ℝ ∞ ρ ∧ (∀ x, 0 ≤ ρ x) ∧
      (∀ x ∉ closedBall (0:X) (1/2), ρ x = 0) ∧ (∫ x, ρ x ∂μ) = 1 := by
  let φ : ContDiffBump (0:X) := ⟨1/4,1/2,by norm_num,by norm_num⟩
  refine ⟨φ.normed μ, φ.contDiff_normed, φ.nonneg_normed, ?_, φ.integral_normed⟩
  intro x hx
  by_contra hn
  have he := subset_tsupport (φ.normed μ) (show x ∈ Function.support (φ.normed μ) from hn)
  rw [φ.tsupport_normed_eq] at he
  exact hx he

namespace Jets

variable {V : ℕ → Type*} [∀ k, NormedAddCommGroup (V k)] [∀ k, InnerProductSpace ℝ (V k)]
  [∀ k, CompleteSpace (V k)]
  {D : ∀ k, V (k+1) →L[ℝ] X →L[ℝ] V k} {B : Set X}

lemma average_gain {ρ : X → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ x, 0 ≤ ρ x) (hρk : ∀ x ∉ closedBall (0:X) (1/2), ρ x = 0)
    (hm : (∫ x, ρ x ∂μ) = 1) (hB : IsCompact B)
    (h : sections D B) {N : ℝ} (hn : 0 < N) (k : ℕ) (t : List X) :
    Real.sqrt (∫ x, ‖derivatives t (avg (law μ ρ) (-displacement N)
      (avg (law μ ρ) (displacement N) (h.val k))) x‖^2 ∂μ) ≤
      Real.sqrt (kernelCost μ (transfer t ρ)) * N^t.length * homogeneous μ hB k h := by
  have : IsProbabilityMeasure (law μ ρ) := law_probability μ hρ.continuous hρ₀ hρk hm
  have hs : Continuous (displacement (X := X) N) := by unfold displacement; fun_prop
  obtain ⟨q,hq⟩ := average_section (law μ ρ) h hs (B' := univ)
    (fun _ hx => (hx (mem_univ _)).elim)
  have hqc := smooth q k
  rw [hq] at hqc
  have hqs := avg_compact (law μ ρ) hs (compact_component hB h k)
  have hk := HasCompactSupport.intro (isCompact_closedBall (0:X) (1/2)) hρk
  rw [reflected_eq_blur μ hρ.continuous hρ₀ hρk,
    commute_derivatives μ N hρ.continuous hk hqc hqs]
  apply (derivative_gain μ hn hρ hk hqc hqs t).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [homogeneous_eq]
  exact Real.sqrt_le_sqrt (avg_sq μ (law μ ρ) hs (h.val k).continuous (compact_component hB h k))

/-- All estimates hold for one and the same smooth output. The constant
in the directional estimate is chosen before the input and N. -/
theorem separation (D : ∀ k, V (k+1) →L[ℝ] X →L[ℝ] V k)
    (hB : IsCompact B) (hb : B ⊆ closedBall (0:X) 1) :
    ∃ C : List X → ℝ, (∀ t, 0 ≤ C t) ∧ ∀ (N : ℝ), 0 < N → ∀ h : sections D B,
      ∃ p : sections D (closedBall (0:X) (1+1/N)), ContDiff ℝ ∞ (p.val 0) ∧
        ∀ k, (∫ x, ‖h.val k x - p.val k x‖^2 ∂μ) ≤ (homogeneous μ hB k h)^2 ∧
          Real.sqrt (∫ x, ‖h.val k x - p.val k x‖^2 ∂μ) ≤
            (2*‖D k‖ / N) * homogeneous μ hB (k+1) h ∧
          ∀ t : List X, Real.sqrt (∫ x, ‖derivatives t (p.val k) x‖^2 ∂μ) ≤
            C t * N^t.length * homogeneous μ hB k h := by
  obtain ⟨ρ,hρ,hρ₀,hρk,hm⟩ := mollifier μ
  have : IsProbabilityMeasure (law μ ρ) := law_probability μ hρ.continuous hρ₀ hρk hm
  refine ⟨fun t => Real.sqrt (kernelCost μ (transfer t ρ)), fun _ => Real.sqrt_nonneg _, ?_⟩
  intro N hn h
  have hs : Continuous (displacement (X := X) N) := by unfold displacement; fun_prop
  obtain ⟨p,hp,he⟩ := smooth_average (law μ ρ) μ hB hb h hs hn (displacement_bound hn)
  refine ⟨p,hp,?_⟩
  intro k
  obtain ⟨hk,hh,hl⟩ := he k
  refine ⟨hh,hl,?_⟩
  intro t
  rw [hk]
  exact average_gain μ hρ hρ₀ hρk hm hB h hn k t

end Jets
end HaefligerThurston.Factor
