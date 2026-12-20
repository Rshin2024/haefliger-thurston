import Orbit.MxBump
import Orbit.WAnalytic
import Orbit.WAvgs
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! The limiting bump values coincide almost everywhere on a tie. -/
noncomputable section
namespace HTOrbit.Mx
open MeasureTheory Filter Metric
open scoped Topology

variable {d : Shape} {x : E d} {r β a L R : ℝ}
  {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {μ : Measure Y} [IsFiniteMeasure μ] {marks : ℕ → ℕ → E d → Y}

theorem tie_bump (w : WAnalytic x r β a L) (hL : 1 ≤ L)
    (B1 B2 u : C(Y,ℝ)) (hb : ∀ y, 0 ≤ u y) (f g : Maps d)
    (h1 : ∀ m k z, B1 (marks m k z) = (w.G m).total (f m z))
    (h2 : ∀ m k z, B2 (marks m k z) = (w.G m).total (g m z))
    (hu : ∀ m k z, u (marks m k z) = near (w.N m) k (f m z) (g m z))
    (hw : ∀ W : C(Y,ℝ), Tendsto (fun m => avg fun k : Fin (w.N m) =>
      ∫ z in closedBall (0 : E d) R, W (marks m k.val z)) (hyperfilter ℕ).toFilter
      (𝓝 (∫ y, W y ∂μ))) :
    ∀ᵐ y ∂μ, u y = 1 → B1 y = B2 y := by
  let F : C(Y,ℝ) :=
    ⟨fun y => u y * |B1 y - B2 y|,
      u.continuous.mul (B1.continuous.sub B2.continuous).abs⟩
  have hp (y : Y) : 0 ≤ F y := mul_nonneg (hb y) (abs_nonneg _)
  let S := closedBall (0 : E d) R
  let b : ℕ → ℝ := fun m => 2 * L * ((w.N m:ℝ)+1) / wh (w.N m) ^ 2
  have hlim : Tendsto (fun m => b m * volume.real S) (hyperfilter ℕ).toFilter (𝓝 0) := by
    have t := (((near_total_tendsto L hL).comp w.hN).mono_left
      Nat.hyperfilter_le_atTop).mul_const (volume.real S)
    rw [zero_mul] at t
    exact t
  have hle : (∫ y, F y ∂μ) ≤ 0 := by
    apply le_of_tendsto_of_tendsto (hw F) hlim
    refine Eventually.of_forall fun m => ?_
    let : Nonempty (Fin (w.N m)) := ⟨⟨0, w.npos m⟩⟩
    apply W.avg_le
    intro k
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    apply norm_setIntegral_le_of_norm_le_const (isCompact_closedBall _ _).measure_lt_top
    intro z _
    rw [Real.norm_of_nonneg (hp _)]
    change u _ * |B1 _ - B2 _| ≤ _
    rw [hu, h1, h2]
    exact near_total (w.data m) hL k.val (f m z) (g m z)
  have hi : Integrable F μ :=
    (integrableOn_univ.mp (F.continuous.continuousOn.integrableOn_compact' isCompact_univ MeasurableSet.univ))
  have hz := (integral_eq_zero_iff_of_nonneg hp hi).mp
    (le_antisymm hle (integral_nonneg hp))
  filter_upwards [hz] with y hy
  intro h
  change u y * |B1 y - B2 y| = 0 at hy
  rw [h, one_mul, abs_eq_zero, sub_eq_zero] at hy
  exact hy

end HTOrbit.Mx
