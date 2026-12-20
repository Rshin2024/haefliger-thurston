import FiniteCritical.CoverPolynomial
import FiniteCritical.CoverSegment

/-! L¹ Taylor approximation on a ball, as used in the concentration step
of Perfectness.tex. A single good Taylor center is selected by averaging.
No measurability hypothesis on a choice of centers is required.
-/

namespace Critical.Cover
open Set Metric MeasureTheory
open scoped ContDiff ENNReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (ν : Measure E) [ν.IsAddHaarMeasure]

/-- Explicit-integral estimate for the actual degree < r Taylor polynomial. -/
theorem exists_taylor_center {r : ℕ} (hr : 0 < r) {f : E → F} (hf : ContDiff ℝ r f)
    (c : E) {R : ℝ} (hR : 0 < R) :
    ∃ y ∈ ball c R,
      (∫ z in ball c R, ‖f z - polynomial f r y z‖ ∂ν) ≤
        (2*R)^r * (2 ^ Module.finrank ℝ E *
          ∫ z in ball c R, ‖iteratedFDeriv ℝ r f z‖ ∂ν) := by
  let g := fun z => ‖iteratedFDeriv ℝ r f z‖
  have hg : Continuous g := hf.continuous_iteratedFDeriv'.norm
  obtain ⟨y,hy,hgood⟩ := exists_segment_center ν hg (fun _ => norm_nonneg _) c hR
  refine ⟨y, hy, ?_⟩
  have hnn (z : E) : 0 ≤ segmentMean g y z :=
    setIntegral_nonneg measurableSet_Ioc (fun _ _ => norm_nonneg _)
  have hi : IntegrableOn (fun z => ‖f z - polynomial f r y z‖) (ball c R) ν :=
    ((hf.continuous.sub (polynomial_smooth f r y).continuous).norm.continuousOn.integrableOn_compact
       (isCompact_closedBall c R)).mono_set ball_subset_closedBall
  calc
    _ ≤ ∫ z in ball c R, (2*R)^r * segmentMean g y z ∂ν := by
      apply setIntegral_mono_on hi ((segmentMean_integrable ν hg c y R).const_mul _)
        isOpen_ball.measurableSet
      intro z hz
      have hd : ‖z-y‖ ≤ 2*R := by
        rw [← dist_eq_norm]
        have ha := mem_ball.mp hy
        have hb := mem_ball.mp hz
        rw [dist_comm y c] at ha
        linarith [dist_triangle z c y]
      exact (polynomial_remainder_le hr hf y z).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hd r) (hnn z))
    _ ≤ _ := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hgood (by positivity)

/-- The desired L¹ Poincaré–Taylor bound. The dimension-order constant is
2^(dim E + r), uniform over the ball, the function and its modulus of continuity.
The codomain is an arbitrary real Banach space. -/
theorem exists_taylor {r : ℕ} (hr : 0 < r) {f : E → F} (hf : ContDiff ℝ r f)
    (c : E) {R a : ℝ} (hR : 0 < R)
    (ha : (∫ z in ball c R, ‖iteratedFDeriv ℝ r f z‖ ∂ν) ≤ a * ν.real (ball c R)) :
    ∃ P : E → F, ContDiff ℝ ∞ P ∧ (∀ z, iteratedFDeriv ℝ r P z = 0) ∧
      (∫ z in ball c R, ‖f z - P z‖ ∂ν) ≤
        2 ^ (Module.finrank ℝ E + r) * R^r * a * ν.real (ball c R) := by
  obtain ⟨y, _, hy⟩ := exists_taylor_center ν hr hf c hR
  refine ⟨polynomial f r y, polynomial_smooth f r y, polynomial_flat f r y, hy.trans ?_⟩
  calc
    _ ≤ (2*R)^r * (2 ^ Module.finrank ℝ E * (a * ν.real (ball c R))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha (by positivity)) (by positivity)
    _ = _ := by rw [mul_pow, pow_add]; ring

end Critical.Cover
