import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Function.L2Space

noncomputable section

open MeasureTheory

namespace HTOrbit

/-- A functional bounded in the pullback seminorm factors through the range,
and Hahn–Banach extends it to the ambient normed space. -/
private theorem extend_on_range {E X : Type} [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (T : E →ₗ[ℝ] X) (L : E →ₗ[ℝ] ℝ) (C : ℝ)
    (h : ∀ v, ‖L v‖ ≤ C * ‖T v‖) :
    ∃ g : StrongDual ℝ X, ∀ v, g (T v) = L v := by
  have same {v w : E} (e : T v = T w) : L v = L w := by
    have hb := h (v - w)
    rw [map_sub, map_sub, e, sub_self, norm_zero, mul_zero] at hb
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hb)
  let R := LinearMap.range T
  have pre (x : R) : ∃ y, T y = x.val := x.property
  choose pick hpick using pre
  let f : R →ₗ[ℝ] ℝ :=
    { toFun := fun x => L (pick x)
      map_add' := by
        intro x y
        rw [← map_add]
        apply same
        rw [map_add, hpick, hpick, hpick]
        rfl
      map_smul' := by
        intro a x
        change L (pick (a • x)) = a • L (pick x)
        rw [← map_smul]
        apply same
        rw [map_smul, hpick, hpick]
        rfl }
  have hf (x : R) : ‖f x‖ ≤ C * ‖x‖ := by
    change ‖L (pick x)‖ ≤ C * ‖x.val‖
    simpa only [hpick] using h (pick x)
  obtain ⟨g, hg, _⟩ := exists_extension_norm_eq R (f.mkContinuous C hf)
  refine ⟨g, fun v => ?_⟩
  let x : R := ⟨T v, LinearMap.mem_range_self T v⟩
  exact (hg x).trans (same (hpick x))

variable {Y : Type} [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {μ : Measure Y} [IsFiniteMeasure μ]

/-- Representation of one bounded linear observation by a measurable real L² function. -/
theorem A_riesz_single (L : C(Y, ℝ) →ₗ[ℝ] ℝ) {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ W : C(Y, ℝ), (L W) ^ 2 ≤ B * (∫ y, (W y) ^ 2 ∂μ)) :
    ∃ V : Y → ℝ, Measurable V ∧ MemLp V 2 μ ∧
      ∀ W : C(Y, ℝ), (∫ y, V y * W y ∂μ) = L W := by
  let T : C(Y, ℝ) →ₗ[ℝ] Lp ℝ 2 μ := (ContinuousMap.toLp 2 μ ℝ).toLinearMap
  have test (W : C(Y, ℝ)) : (T W : Y → ℝ) =ᵐ[μ] W :=
    ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) μ W
  have sq (W : C(Y, ℝ)) : ‖T W‖ ^ 2 = ∫ y, (W y) ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [test W] with y hy
    rw [hy, Real.inner_apply, pow_two]
  have bound (W : C(Y, ℝ)) : ‖L W‖ ≤ Real.sqrt B * ‖T W‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    rw [Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt hb, sq]
    exact h W
  obtain ⟨g, hg⟩ := extend_on_range T L (Real.sqrt B) bound
  let v := (InnerProductSpace.toDual ℝ (Lp ℝ 2 μ)).symm g
  refine ⟨v, (Lp.stronglyMeasurable v).measurable, Lp.memLp v, ?_⟩
  intro W
  calc
    (∫ y, v y * W y ∂μ) = inner ℝ v (T W) := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [test W] with y hy
      rw [hy, Real.inner_apply]
    _ = g (T W) := InnerProductSpace.toDual_symm_apply
    _ = L W := hg W

end HTOrbit
