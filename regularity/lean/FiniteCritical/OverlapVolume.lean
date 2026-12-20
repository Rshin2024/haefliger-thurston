import FiniteCritical.OverlapBase
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Volume of the enlarged exceptional set

The determinant bound is chosen on a single compact operator ball. It
depends only on the ambient space and the common Lipschitz constant.
-/

noncomputable section
namespace Critical.Overlap
open Set Metric MeasureTheory
open scoped NNReal ENNReal

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X]

theorem det_bound (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] (L : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ u : X →L[ℝ] X, ‖u‖ ≤ L^2 → |u.det| ≤ A := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : X →L[ℝ] X) (L^2)).exists_bound_of_continuousOn
    ContinuousLinearMap.continuous_det.continuousOn
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right ..), fun u hu => ?_⟩
  rw [← Real.norm_eq_abs]
  exact (hC u (by simpa)).trans (le_max_left ..)

variable [MeasurableSpace X] [BorelSpace X] {J : Type*} [Fintype J]
  {g : J → X ≃ X} {E : Set X} {L A : ℝ}

omit [Fintype J] in
lemma BiLip.pair_measure (h : BiLip g L) (μ : Measure X) [μ.IsAddHaarMeasure]
    (hA : ∀ u : X →L[ℝ] X, ‖u‖ ≤ L^2 → |u.det| ≤ A)
    (hE : MeasurableSet E) (i k : J) (hi : Differentiable ℝ (g i).symm)
    (hk : Differentiable ℝ (g k)) :
    μ ((g i).symm '' (g k '' E)) ≤ ENNReal.ofReal A * μ E := by
  let f := (g i).symm ∘ g k
  have hd : Differentiable ℝ f := hi.comp hk
  let c : ℝ≥0 := ⟨L,h.pos.le⟩
  have hl : LipschitzWith (c*c) f :=
    (LipschitzWith.of_dist_le_mul (K:=c) (h.rev i)).comp
      (LipschitzWith.of_dist_le_mul (K:=c) (h.fwd k))
  rw [← image_comp]
  refine (addHaar_image_le_lintegral_abs_det_fderiv (f:=f) (f':=fderiv ℝ f) μ hE
    (fun x _ => (hd x).hasFDerivAt.hasFDerivWithinAt)).trans ?_
  rw [← setLIntegral_const]
  apply lintegral_mono
  intro x
  exact ENNReal.ofReal_le_ofReal (hA _
    (by rw [pow_two]; exact norm_fderiv_le_of_lipschitz ℝ (x₀:=x) hl))

/-- Estimate |O| ≤ C N² |E|, with no measurability needed for the union. -/
theorem BiLip.volume (h : BiLip g L) (μ : Measure X) [μ.IsAddHaarMeasure]
    (hA : ∀ u : X →L[ℝ] X, ‖u‖ ≤ L^2 → |u.det| ≤ A)
    (hE : MeasurableSet E) (hf : ∀ i, Differentiable ℝ (g i))
    (hb : ∀ i, Differentiable ℝ (g i).symm) :
    μ (enlarge g E) ≤ ENNReal.ofReal A * (Fintype.card J : ℝ≥0∞)^2 * μ E := by
  rw [enlarge_eq_images]
  apply (measure_iUnion_fintype_le μ _).trans
  calc
    _ ≤ ∑ _i : J, ∑ _k : J, ENNReal.ofReal A * μ E := by
      apply Finset.sum_le_sum
      intro i _
      apply (measure_iUnion_fintype_le μ _).trans
      exact Finset.sum_le_sum fun k _ => h.pair_measure μ hA hE i k (hb i) (hf k)
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; ring

/-- Choosing v once the finite family and the target volume have been fixed.
The bound is uniform over all measurable exceptional sets. -/
theorem BiLip.volume_small (h : BiLip g L) (μ : Measure X) [μ.IsAddHaarMeasure]
    (hf : ∀ i, Differentiable ℝ (g i)) (hb : ∀ i, Differentiable ℝ (g i).symm)
    {v : ℝ} (hv : 0 < v) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ E : Set X, MeasurableSet E → μ E ≤ ENNReal.ofReal δ →
        μ (enlarge g E) ≤ ENNReal.ofReal v := by
  obtain ⟨A,ha,hA⟩ := det_bound X L
  let B := A * (Fintype.card J : ℝ)^2
  have hB : 0 ≤ B := by unfold B; positivity
  let δ := v / (1+B)
  have hd : 0 < δ := div_pos hv (by positivity)
  refine ⟨δ,hd,fun E hE he => (h.volume μ hA hE hf hb).trans ?_⟩
  apply (mul_le_mul_right he _).trans
  have hu : B * δ ≤ v := by
    have e : δ * (1+B) = v := div_mul_cancel₀ v (by positivity)
    linarith
  have eq : ENNReal.ofReal B = ENNReal.ofReal A * (Fintype.card J : ℝ≥0∞)^2 := by
    unfold B
    rw [ENNReal.ofReal_mul ha.le, ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  rw [← eq, ← ENNReal.ofReal_mul hB]
  exact ENNReal.ofReal_le_ofReal hu

end Critical.Overlap

