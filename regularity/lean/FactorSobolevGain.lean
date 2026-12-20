import FactorOrders

/-!
# The three homogeneous estimates for one smooth low pass

The constant in the smoothing gain may depend on the number of added
derivatives and the chosen coordinate directions. It is uniform in the
initial derivative order, the scale, and the input.
-/

noncomputable section
namespace HaefligerThurston.Factor.Jets
open MeasureTheory Set Metric Kernel
open scoped ContDiff

variable {X I : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [μ.IsAddHaarMeasure] [Fintype I]
  {V : ℕ → Type*} [∀ k, NormedAddCommGroup (V k)] [∀ k, InnerProductSpace ℝ (V k)]
  [∀ k, CompleteSpace (V k)]
  {D : ∀ k, V (k+1) →L[ℝ] X →L[ℝ] V k} {B : Set X} {e : I → X}

/-- Full ordered-tensor version of the frequency separation. -/
theorem homogeneous_separation (he : Ordered D e)
    (hB : IsCompact B) (hb : B ⊆ closedBall (0:X) 1) :
    ∃ C : ℕ → ℝ, (∀ j, 0 ≤ C j) ∧ ∀ (N : ℝ), 0 < N → ∀ h : sections D B,
      ∃ p : sections D (closedBall (0:X) (1+1/N)), ContDiff ℝ ∞ (p.val 0) ∧
        ∀ k, (∫ x, ‖h.val k x - p.val k x‖^2 ∂μ) ≤ (homogeneous μ hB k h)^2 ∧
          Real.sqrt (∫ x, ‖h.val k x - p.val k x‖^2 ∂μ) ≤
            (2*‖D k‖ / N) * homogeneous μ hB (k+1) h ∧
          ∀ j : ℕ, homogeneous μ (isCompact_closedBall _ _) (k+j) p ≤
            C j * N^j * homogeneous μ hB k h := by
  obtain ⟨c,hc,hsep⟩ := separation μ D hB hb
  let W := fun j => ∑ u : Fin j → I, (c (dirs e j u))^2
  have hw : ∀ j, 0 ≤ W j := fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨fun j => Real.sqrt (W j), fun _ => Real.sqrt_nonneg _, ?_⟩
  intro N hn h
  obtain ⟨p,hp,hs⟩ := hsep N hn h
  refine ⟨p,hp,?_⟩
  intro k
  obtain ⟨h1,h2,h3⟩ := hs k
  refine ⟨h1,h2,?_⟩
  intro j
  have hh := apply_nonneg (homogeneous μ (D := D) hB k) h
  apply (sq_le_sq₀ (apply_nonneg _ _) (by positivity)).mp
  rw [← ordered_integral μ he, mul_pow, mul_pow, Real.sq_sqrt (hw _)]
  unfold W
  rw [Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro u _
  have ht := h3 (dirs e j u)
  rw [dirs_length] at ht
  have hq := pow_le_pow_left₀ (Real.sqrt_nonneg _) ht 2
  rw [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _), mul_pow, mul_pow] at hq
  exact hq

end HaefligerThurston.Factor.Jets
