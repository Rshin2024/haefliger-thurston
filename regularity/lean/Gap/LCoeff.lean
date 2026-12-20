import Gap.LData

/-! # Scalar test functions from finite interval samples

The square root absorbs the quadrature weight and the factor 3/2. The
half-open intervals agree with the convention defining the Hilbert mean.
-/

noncomputable section
namespace Gap.Local

open MeasureTheory Set
variable {N ε : ℝ}

namespace Samples

def coeff (s : Samples N ε) (j : s.J) : ℝ → ℝ :=
  (Ico (s.u j) (s.u j + 1/N)).indicator (fun _ => Real.sqrt (3/2 * s.q j) * N)

theorem meas (s : Samples N ε) (j : s.J) : Measurable (s.coeff j) :=
  measurable_const.indicator measurableSet_Ico

theorem bound (s : Samples N ε) (j : s.J) : ∃ C : ℝ, ∀ x, |s.coeff j x| ≤ C := by
  refine ⟨|Real.sqrt (3/2 * s.q j) * N|,fun x => ?_⟩
  unfold coeff
  by_cases hx : x ∈ Ico (s.u j) (s.u j + 1/N)
  · rw [Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem hx,abs_zero]
    exact abs_nonneg _

theorem coeff_mul (s : Samples N ε) (j : s.J) (f : ℝ → ℝ) :
    (fun t => s.coeff j t * f t) =
      (Ico (s.u j) (s.u j + 1/N)).indicator
        (fun t => Real.sqrt (3/2 * s.q j) * N * f t) := by
  funext t
  unfold coeff
  by_cases ht : t ∈ Ico (s.u j) (s.u j + 1/N)
  · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht]
  · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, zero_mul]

/-- Each test vanishes off its own compact interval. -/
theorem compact (s : Samples N ε) (j : s.J) : HasCompactSupport (s.coeff j) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := s.u j) (b := s.u j + 1/N))
  intro t ht
  apply Ico_subset_Icc_self
  by_contra h
  exact ht (Set.indicator_of_notMem h _)

/-- The pairing is genuinely integrable for any representative of a vector in H. -/
theorem integrable_mul (s : Samples N ε) (j : s.J) {x : H} {f : ℝ → ℝ}
    (hx : ⇑x =ᵐ[volume] f) : Integrable (fun t => s.coeff j t * f t) := by
  have hf : MemLp f 2 volume := (memLp_congr_ae hx).mp (Lp.memLp x)
  let I := Ico (s.u j) (s.u j + 1/N)
  have : IsFiniteMeasure (volume.restrict I) := by
    constructor
    rw [Measure.restrict_apply_univ]
    exact measure_Ico_lt_top
  rw [s.coeff_mul j f, integrable_indicator_iff measurableSet_Ico]
  exact ((hf.restrict I).integrable (by norm_num)).const_mul _

theorem pairing (s : Samples N ε) (j : s.J) {x : H} {f : ℝ → ℝ}
    (hx : ⇑x =ᵐ[volume] f) :
    (∫ t, s.coeff j t * f t) = Real.sqrt (3/2 * s.q j) * mean N x (s.u j) := by
  have he : (∫ t in Ico (s.u j) (s.u j + 1/N), f t) =
      ∫ t in Ico (s.u j) (s.u j + 1/N), x t :=
    integral_congr_ae (ae_restrict_of_ae hx.symm)
  rw [s.coeff_mul j f,integral_indicator measurableSet_Ico,integral_const_mul,
    he,mul_assoc,mean]

theorem sum (s : Samples N ε) {x : H} {f : ℝ → ℝ} (hx : ⇑x =ᵐ[volume] f) :
    (∑ j, (∫ t, s.coeff j t * f t)^2) = (3/2:ℝ) * ∑ j, s.q j * (mean N x (s.u j))^2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [s.pairing j hx,mul_pow,Real.sq_sqrt (mul_nonneg (by norm_num) (s.pos j)),mul_assoc]

end Samples
end Gap.Local
