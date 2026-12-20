import Orbit.ARieszDefs
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Diagonal Gram bounds for the continuous masks of the tie classes. -/
noncomputable section
namespace HTOrbit
open MeasureTheory

variable {d : Shape} {G Y : Type} [TopologicalSpace Y] [CompactSpace Y]
  [MeasurableSpace Y] [BorelSpace Y] {μ : Measure Y} [IsFiniteMeasure μ]
  {tie : Y → G → G → Prop} {u : Ultrafilter ℕ} {U : G → C(Y, ℝ) → Weight d}

private theorem gram_integrable {g : Y → ℝ} (hg : Continuous g) : Integrable g μ :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem A_diag (h : ATest μ tie u U) {B : ℝ} (hb : 0 ≤ B)
    (hw : ∀ a, ∀ᵐ y ∂μ, h.weight a y ≤ B) (a : G) (W : C(Y, ℝ)) :
    (∫ y, h.weight a y * h.tag a a y * W y * W y ∂μ) ≤ B * ∫ y, (W y)^2 ∂μ := by
  rw [← integral_const_mul]
  refine integral_mono_ae (gram_integrable ?_) (gram_integrable ?_) ?_
  · exact (((h.weight a).continuous.mul (h.tag a a).continuous).mul W.continuous).mul
      W.continuous
  · exact continuous_const.mul (W.continuous.pow 2)
  filter_upwards [hw a, h.tag_eq a a] with y hy ht
  by_cases he : tie y a a
  · rw [ht.1 he, mul_one, mul_assoc, ← sq]
    exact mul_le_mul_of_nonneg_right hy (sq_nonneg _)
  · rw [ht.2 he, mul_zero, zero_mul, zero_mul]
    exact mul_nonneg hb (sq_nonneg _)

/-- Only one selected member of a tie class can contribute to a Gram sum. -/
theorem A_masked (h : ATest μ tie u U) {B : ℝ} (hb : 0 ≤ B)
    (hw : ∀ a, ∀ᵐ y ∂μ, h.weight a y ≤ B) (F : G → C(Y, ℝ))
    (hf : ∀ᵐ y ∂μ, (∀ a, F a y = 0 ∨ F a y = 1) ∧
      (∀ a b, tie y a b → F a y ≠ 0 → F b y ≠ 0 → a = b) ∧
      (∀ a, ∃ b, tie y a b ∧ F b y = 1))
    (S : Finset G) (W : G → C(Y, ℝ)) :
    (∑ a ∈ S, ∑ b ∈ S, ∫ y, h.weight a y * h.tag a b y *
      (F a * W a) y * (F b * W b) y ∂μ) ≤ B * (∑ a ∈ S, ∫ y, (W a y)^2 ∂μ) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a ha => ?_
  rw [Finset.sum_eq_single_of_mem a ha]
  · refine (A_diag h hb hw a (F a * W a)).trans (mul_le_mul_of_nonneg_left ?_ hb)
    refine integral_mono_ae (gram_integrable ((F a * W a).continuous.pow 2))
      (gram_integrable ((W a).continuous.pow 2)) ?_
    filter_upwards [hf] with y hy
    rw [ContinuousMap.mul_apply]
    rcases hy.1 a with hz | ho
    · rw [hz, zero_mul, zero_pow (by decide : 2 ≠ 0)]
      exact sq_nonneg _
    · rw [ho, one_mul]
  · intro b _ hba
    apply integral_eq_zero_of_ae
    filter_upwards [hf, h.tag_eq a b] with y hy ht
    simp only [Pi.zero_apply, ContinuousMap.mul_apply]
    by_cases he : tie y a b
    · by_cases ha0 : F a y = 0
      · simp [ha0]
      have hb0 : F b y = 0 := by
        by_contra hn
        exact hba (hy.2.1 a b he ha0 hn).symm
      simp [hb0]
    · simp [ht.2 he]

end HTOrbit
