import Orbit.MxBand
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # The integrated dyadic defect and binary limit coordinates -/

noncomputable section
namespace HTOrbit.Mx
open MeasureTheory Filter
open scoped Topology

variable {α ι : Type} [MeasurableSpace α] {d : Shape}

theorem binary_of_integral_zero {μ : Measure α} {u : α → ℝ}
    (hb : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (hi : Integrable (fun x => u x * (1 - u x)) μ)
    (hz : (∫ x, u x * (1 - u x) ∂μ) = 0) :
    ∀ᵐ x ∂μ, u x = 0 ∨ u x = 1 := by
  have hp (x : α) : 0 ≤ u x * (1 - u x) :=
    mul_nonneg (hb x).1 (sub_nonneg.mpr (hb x).2)
  have he := (integral_eq_zero_iff_of_nonneg hp hi).mp hz
  filter_upwards [he] with x hx
  exact (mul_eq_zero.mp hx).imp_right fun h => (sub_eq_zero.mp h).symm

/-- Uniform in the two endpoints, even when they vary with the sample. -/
theorem near_integral_bound (μ : Measure α) [IsFiniteMeasure μ] (n : ℕ)
    (x y : α → E d) :
    (∫ t, avg (fun k : Fin n => near n k.val (x t) (y t) *
      (1 - near n k.val (x t) (y t))) ∂μ) ≤ μ.real Set.univ * (2 / (n:ℝ)) := by
  rw [← smul_eq_mul, ← integral_const]
  refine integral_mono_of_nonneg (ae_of_all _ ?_) (integrable_const _) (ae_of_all _ ?_)
  · intro t
    unfold avg
    exact div_nonneg (Finset.sum_nonneg fun k _ =>
      mul_nonneg (near_nonneg _ _ _ _) (sub_nonneg.mpr (near_le_one _ _ _ _)))
      (Nat.cast_nonneg _)
  · exact fun t => near_avg n (x t) (y t)

theorem near_integral_tendsto (μ : Measure α) [IsFiniteMeasure μ]
    {l : Filter ι} {N : ι → ℕ} (hN : Tendsto N l atTop) (x y : ι → α → E d) :
    Tendsto (fun m => ∫ t, avg (fun k : Fin (N m) => near (N m) k.val (x m t) (y m t) *
      (1 - near (N m) k.val (x m t) (y m t))) ∂μ) l (𝓝 0) := by
  have hr : Tendsto (fun m => 2 / (N m:ℝ)) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hN)
  have h := hr.const_mul (μ.real Set.univ)
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h ?_
    (fun m => near_integral_bound μ (N m) (x m) (y m))
  intro m
  apply integral_nonneg
  intro t
  unfold avg
  exact div_nonneg (Finset.sum_nonneg fun k _ =>
    mul_nonneg (near_nonneg _ _ _ _) (sub_nonneg.mpr (near_le_one _ _ _ _)))
    (Nat.cast_nonneg _)

open Metric

/-- A proximity coordinate in a weak limit of the marked orbits is binary
almost everywhere, uniformly for any choices of the two actor sequences. -/
theorem binary_of_weak {Y : Type} [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {N : ℕ → ℕ} {R : ℝ}
    {marks : ℕ → ℕ → E d → Y} {μ : Measure Y} [IsFiniteMeasure μ]
    (hN : Tendsto N atTop atTop) (hc : ∀ m k, Continuous (marks m k))
    (hw : ∀ W : C(Y,ℝ), Tendsto (fun m => avg fun k : Fin (N m) =>
      ∫ x in closedBall (0 : E d) R, W (marks m k.val x))
      (hyperfilter ℕ).toFilter (𝓝 (∫ y, W y ∂μ)))
    (u : C(Y,ℝ)) (hb : ∀ y, 0 ≤ u y ∧ u y ≤ 1) (a b : Maps d)
    (he : ∀ m k x, u (marks m k x) = near (N m) k (a m x) (b m x)) :
    ∀ᵐ y ∂μ, u y = 0 ∨ u y = 1 := by
  let W : C(Y,ℝ) := ⟨fun y => u y * (1 - u y),
    u.continuous.mul (continuous_const.sub u.continuous)⟩
  let K := closedBall (0 : E d) R
  have hK : IsCompact K := isCompact_closedBall _ _
  let : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
  have hi (m : ℕ) (k : Fin (N m)) :
      IntegrableOn (fun x => W (marks m k.val x)) K :=
    (W.continuous.comp (hc m k.val)).continuousOn.integrableOn_compact hK
  have hW (m k x) : W (marks m k x) = near (N m) k (a m x) (b m x) *
      (1 - near (N m) k (a m x) (b m x)) := by
    change u _ * (1 - u _) = _
    rw [he]
  have ht := near_integral_tendsto (volume.restrict K) hN
    (fun m x => a m x) (fun m x => b m x)
  have hh : Tendsto (fun m => avg fun k : Fin (N m) => ∫ x in K, W (marks m k.val x))
      (hyperfilter ℕ).toFilter (𝓝 0) := by
    refine (ht.mono_left Nat.hyperfilter_le_atTop).congr (fun m => ?_)
    simp only [← hW, avg, integral_div]
    rw [integral_finsetSum _ (fun k _ => hi m k)]
  exact binary_of_integral_zero hb
    (W.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (tendsto_nhds_unique (hw W) hh)

end HTOrbit.Mx
