import Orbit.WAnalytic
import Orbit.FTotal
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Order.Filter.Ultrafilter.Basic

/-! # The common support ball and positive mass in the weak limit -/

noncomputable section
namespace HTOrbit.Mx
open Filter MeasureTheory Metric
open scoped Topology

variable {d : Shape} {x : E d} {r β a L R : ℝ}

theorem total_zero (w : WAnalytic x r β a L)
    (hx : closedBall x r ⊆ closedBall (0 : E d) R) (m : ℕ) (y : E d)
    (hy : y ∉ closedBall (0 : E d) R) : (w.G m).total y = 0 :=
  (w.data m).total_out y (fun h => hy (hx h))

/-- The positive lower bound on every grid survives testing the weak limit
against the same continuous scalar function of the total coordinate. -/
theorem mass_of_weak {Y : Type} [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {μ : Measure Y} [IsFiniteMeasure μ]
    {marks : ℕ → ℕ → E d → Y} (w : WAnalytic x r β a L) (hβ : 0 < β)
    (hx : closedBall x r ⊆ closedBall (0 : E d) R) (B : C(Y,ℝ))
    (hb : ∀ m k y, B (marks m k y) = (w.G m).total y)
    (hw : ∀ W : C(Y,ℝ), Tendsto (fun m => avg fun k : Fin (w.N m) =>
      ∫ y in closedBall (0 : E d) R, W (marks m k.val y))
      (hyperfilter ℕ).toFilter (𝓝 (∫ y, W y ∂μ))) :
    0 < ∫ y, max 0 (2 * B y - 1) * (B y)^2 ∂μ := by
  let W : C(Y,ℝ) := ⟨fun y => max 0 (2 * B y - 1) * (B y)^2, by fun_prop⟩
  refine hβ.trans_le (ge_of_tendsto' (hw W) fun m => ?_)
  have hi (k : Fin (w.N m)) :
      (∫ y in closedBall (0 : E d) R, W (marks m k.val y)) =
        ∫ y, max 0 (2 * (w.G m).total y - 1) * ((w.G m).total y)^2 := by
    simp only [W, ContinuousMap.coe_mk, hb]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    simp [total_zero w hx m y hy]
  have hn : 0 < (w.N m : ℝ) := Nat.cast_pos.mpr (w.npos m)
  simp only [avg, hi, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_div_cancel_left₀ _ hn.ne']
  exact w.mass m

end HTOrbit.Mx
