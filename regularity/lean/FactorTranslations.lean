import FactorConvolution
import FactorPoincare

/-!
# Translation estimate and gain of one inverse frequency

The result holds for any compactly parametrized probability average
whose translations have norm at most R. The reflected double average
has translations of norm at most 2R. In the mollifier application
R = 1/(2N).
-/

noncomputable section
namespace HaefligerThurston.Factor
open MeasureTheory Set

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [μ.IsAddHaarMeasure]
  {V : ℕ → Type*} [∀ k, NormedAddCommGroup (V k)] [∀ k, InnerProductSpace ℝ (V k)]
  {D : ∀ k, V (k+1) →L[ℝ] X →L[ℝ] V k} {B : Set X}

namespace Jets

theorem shift_sq (hB : IsCompact B) (h : sections D B) (k : ℕ) (v : X)
    {R : ℝ} (hv : ‖v‖ ≤ R) :
    (∫ x, ‖h.val k x - h.val k (x+v)‖^2 ∂μ) ≤
      4*(‖D k‖*R)^2 * (homogeneous μ hB (k+1) h)^2 := by
  let f := fun x => h.val k x - h.val k (x+v)
  have hc : Continuous f := by unfold f; fun_prop
  have hk := compact_component hB h k
  have hf : HasCompactSupport f := hk.sub (hk.comp_homeomorph (Homeomorph.addRight v))
  rw [homogeneous_sq]
  apply integrate_shift μ hf.isCompact v (by fun_prop) _ (by fun_prop) _
    (fun _ => sq_nonneg _) (by positivity)
  · intro x _
    let g := fun t => ray h k x v t - h.val k (x+v)
    have hd : ∀ t, HasDerivAt g (slope h k x v t) t :=
      fun t => (ray_deriv h k x v t).sub_const _
    have hz : g 1 = 0 := by simp [g, ray]
    have h1 := Ray.initial hd (slope_cont ..) hz
    have h2 := energy_slope h 0 k x hv
    have he := h1.trans (mul_le_mul_of_nonneg_left h2 (by norm_num))
    simpa only [Ray.energy, g, ray, zero_smul, add_zero, mul_zero, pow_zero,
      one_mul, mul_assoc] using he
  · intro x hx
    have he : f x = 0 := by
      by_contra hn
      exact hx (subset_tsupport f hn)
    change ‖f x‖^2 = _
    simp [he]
  · exact (compact_component hB h (k+1)).comp_left (g := fun y => ‖y‖^2) (by simp)

end Jets

variable {Ω : Type*}
  [TopologicalSpace Ω] [CompactSpace Ω] [SecondCountableTopology Ω] [T2Space Ω]
  [MeasurableSpace Ω] [BorelSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]

namespace Mean

omit [NormedSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] [T2Space Ω] in
lemma avg_comp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {s t : Ω → X} (hs : Continuous s) (ht : Continuous t)
    {f : X → E} (hf : Continuous f) :
    avg ν s (avg ν t f) = avg (ν.prod ν) (fun w => s w.1 + t w.2) f := by
  funext x
  have hc : Continuous (fun w : Ω × Ω => f (x + (s w.1 + t w.2))) := by fun_prop
  have hi := hc.integrable_of_hasCompactSupport (μ := ν.prod ν)
    (HasCompactSupport.of_compactSpace _)
  unfold avg
  rw [integral_prod _ hi]
  simp only [add_assoc]

theorem mean_error {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {s : Ω → X} (hs : Continuous s) {f : X → E} (hf : Continuous f)
    (hk : HasCompactSupport f) {A : ℝ}
    (hshift : ∀ w, (∫ x, ‖f x - f (x+s w)‖^2 ∂μ) ≤ A) :
    (∫ x, ‖f x - avg ν s f x‖^2 ∂μ) ≤ A := by
  obtain ⟨K,hK,h⟩ := common_support hs hk
  let F := fun x w => f x - f (x+s w)
  have hc : Continuous (Function.uncurry F) := by unfold Function.uncurry F; fun_prop
  have hsup : ∀ x ∉ tsupport f ∪ K, ∀ w, F x w = 0 := by
    intro x hx w
    have hx' : f x = 0 := by
      by_contra hn
      exact hx (Or.inl (subset_tsupport f hn))
    have hxK : x ∉ K := fun hk' => hx (Or.inr hk')
    simp [F,hx',h x hxK w]
  have h1 := energy μ ν hc (hk.isCompact.union hK) hsup
  have he (x : X) : f x - avg ν s f x = ∫ w, F x w ∂ν := by
    have hcont : Continuous (fun w => f (x+s w)) := by fun_prop
    unfold F avg
    rw [integral_sub (integrable_const _) (hcont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)), integral_const, probReal_univ, one_smul]
  simp_rw [he]
  apply h1.trans
  have h2 : (∫ w, (∫ x, ‖F x w‖^2 ∂μ) ∂ν) ≤ ∫ _ : Ω, A ∂ν :=
    integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ =>
      integral_nonneg fun _ => sq_nonneg _)) (integrable_const _) (Filter.Eventually.of_forall hshift)
  simpa only [integral_const, probReal_univ, one_smul] using h2

end Mean

namespace Jets
open Mean

theorem high_pass_gain [∀ k, CompleteSpace (V k)] (hB : IsCompact B)
    (h : sections D B) (k : ℕ) {s : Ω → X} (hs : Continuous s)
    {R : ℝ} (hR : 0 ≤ R) (hr : ∀ w, ‖s w‖ ≤ R) :
    Real.sqrt (∫ x, ‖h.val k x - avg ν (-s) (avg ν s (h.val k)) x‖^2 ∂μ) ≤
      2 * (‖D k‖ * (2*R)) * homogeneous μ hB (k+1) h := by
  have hn := apply_nonneg (homogeneous μ (D := D) hB (k+1)) h
  rw [avg_comp ν hs.neg hs (h.val k).continuous]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, mul_pow 2, show (2:ℝ)^2 = 4 by norm_num]
  apply mean_error μ (ν.prod ν) (by fun_prop) (h.val k).continuous (compact_component hB h k)
  intro w
  apply shift_sq μ hB h k
  rw [Pi.neg_apply]
  exact (norm_add_le ..).trans (by rw [norm_neg, two_mul]; exact add_le_add (hr _) (hr _))

end Jets
end HaefligerThurston.Factor
