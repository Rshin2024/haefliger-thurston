import FactorTranslations
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Averaging is compatible with the derivative equations

The double average has a smooth representative on the enlarged ball.
The exact contraction and inverse-frequency gain are valid on every
component of this same representative.
-/

noncomputable section
namespace HaefligerThurston.Factor.Jets
open MeasureTheory Set Metric Mean
open scoped ContDiff

variable {X Ω : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {V : ℕ → Type*} [∀ k, NormedAddCommGroup (V k)] [∀ k, InnerProductSpace ℝ (V k)]
  [∀ k, CompleteSpace (V k)]
  {D : ∀ k, V (k+1) →L[ℝ] X →L[ℝ] V k} {B : Set X}
  [TopologicalSpace Ω] [CompactSpace Ω] [SecondCountableTopology Ω] [T2Space Ω]
  [MeasurableSpace Ω] [BorelSpace Ω]
  (ν : Measure Ω) [IsProbabilityMeasure ν]

omit [SecondCountableTopology Ω] [T2Space Ω] in
lemma average_derivative (h : sections D B) (k : ℕ) {s : Ω → X} (hs : Continuous s) (x : X) :
    HasFDerivAt (avg ν s (h.val k)) (D k (avg ν s (h.val (k+1)) x)) x := by
  let F := fun y w => h.val k (y+s w)
  let G := fun y w => D k (h.val (k+1) (y+s w))
  have hc (y : X) : Continuous (F y) := by unfold F; fun_prop
  have hi (y : X) : Integrable (F y) ν :=
    (hc y).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcG : Continuous (Function.uncurry G) := by unfold G Function.uncurry; fun_prop
  have hg : Continuous (G x) := by unfold G; fun_prop
  have hg' : Integrable (G x) ν :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨C,hC⟩ := ((isCompact_closedBall x 1).prod isCompact_univ).exists_bound_of_continuousOn
    hcG.continuousOn
  have hd (y : X) (w : Ω) : HasFDerivAt (fun z => F z w) (G y w) y := by
    have ha : HasFDerivAt (fun z => z+s w) (ContinuousLinearMap.id ℝ X) y :=
      (hasFDerivAt_id y).add_const (s w)
    have ht := (derivative h k (y+s w)).comp y ha
    rw [ContinuousLinearMap.comp_id] at ht
    exact ht
  have hm := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := F) (F' := G) (bound := fun _ => C) (closedBall_mem_nhds x zero_lt_one)
    (Filter.Eventually.of_forall fun y => (hi y).1) (hi x) hg'.1
    (Filter.Eventually.of_forall fun w y hy => hC (y,w) ⟨hy,mem_univ _⟩)
    (integrable_const C) (Filter.Eventually.of_forall fun w y _ => hd y w)
  have hj : Integrable (fun w => h.val (k+1) (x+s w)) ν :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)
  have he : (∫ w, G x w ∂ν) = D k (avg ν s (h.val (k+1)) x) :=
    (D k).integral_comp_comm hj
  rw [he] at hm
  exact hm

omit [T2Space Ω] in
lemma average_section (h : sections D B) {s : Ω → X} (hs : Continuous s)
    {B' : Set X} (hout : ∀ x ∉ B', ∀ w, x+s w ∉ B) :
    ∃ p : sections D B', ∀ k, ⇑(p.val k) = avg ν s (h.val k) := by
  let p : ∀ k, C(X,V k) := fun k => ⟨_, avg_cont ν hs (h.val k).continuous⟩
  have hp : p ∈ sections D B' := by
    refine ⟨fun k x => average_derivative ν h k hs x, ?_⟩
    intro k x hx
    change (∫ w, h.val k (x+s w) ∂ν) = 0
    have hz (w : Ω) := supported h k (x+s w) (hout x hx w)
    simp [hz]
  exact ⟨⟨p,hp⟩, fun _ => rfl⟩

variable [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [μ.IsAddHaarMeasure]

/-- A compactly supported law of scales 1/(2N) gives a regularization
with support enlarged by 1/N and the two residual bounds. -/
theorem smooth_average (hB : IsCompact B) (hb : B ⊆ closedBall (0:X) 1)
    (h : sections D B) {s : Ω → X} (hs : Continuous s) {N : ℝ}
    (hn : 0 < N) (hr : ∀ w, ‖s w‖ ≤ 1/(2*N)) :
    ∃ p : sections D (closedBall (0:X) (1+1/N)), ContDiff ℝ ∞ (p.val 0) ∧
      ∀ k, ⇑(p.val k) = avg ν (-s) (avg ν s (h.val k)) ∧
        (∫ x, ‖h.val k x - p.val k x‖^2 ∂μ) ≤ (homogeneous μ hB k h)^2 ∧
        Real.sqrt (∫ x, ‖h.val k x - p.val k x‖^2 ∂μ) ≤
          (2*‖D k‖ / N) * homogeneous μ hB (k+1) h := by
  let t := fun w : Ω × Ω => (-s) w.1 + s w.2
  have ht : Continuous t := by unfold t; fun_prop
  have hrad (w : Ω × Ω) : ‖t w‖ ≤ 1/N := by
    unfold t
    apply (norm_add_le ..).trans
    rw [Pi.neg_apply, norm_neg]
    apply (add_le_add (hr w.1) (hr w.2)).trans_eq
    field_simp; ring
  have hout : ∀ x ∉ closedBall (0:X) (1+1/N), ∀ w, x+t w ∉ B := by
    intro x hx w hi
    have hl := hb hi
    rw [mem_closedBall, dist_zero_right] at hl hx
    have hnorm := norm_sub_le (x+t w) (t w)
    rw [add_sub_cancel_right] at hnorm
    linarith [hrad w]
  obtain ⟨p,hp⟩ := average_section (ν.prod ν) h ht hout
  refine ⟨p,smooth p 0,?_⟩
  intro k
  have he := (hp k).trans (avg_comp ν hs.neg hs (h.val k).continuous).symm
  refine ⟨he,?_,?_⟩
  · rw [he, homogeneous_sq]
    exact (le_add_of_nonneg_right (integral_nonneg (fun _ => sq_nonneg _))).trans
      (reflected_high_pass μ ν hs (h.val k).continuous (compact_component hB h k))
  · rw [he]
    have hgain := high_pass_gain μ ν hB h k hs (by positivity) hr
    rw [show 2*(‖D k‖*(2*(1/(2*N)))) = 2*‖D k‖/N by field_simp] at hgain
    exact hgain

end HaefligerThurston.Factor.Jets
