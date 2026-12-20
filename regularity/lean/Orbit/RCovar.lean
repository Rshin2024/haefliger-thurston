import Orbit.RChange
import Orbit.AUnique
import Orbit.RTheory
import Orbit.REmp

/-! Covariance of the projected logarithmic derivative follows by continuous
testing. Each tensor coordinate is tested after a change of variables. -/
noncomputable section
namespace HTOrbit.R
open MeasureTheory Filter
open scoped Topology

variable {d : Shape} {G Y : Type} [Group G] [TopologicalSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] [CompactSpace Y] {μ : Measure Y}

private theorem mul_test {f : Y → ℝ} (hf : Integrable f μ) (U : C(Y, ℝ)) :
    Integrable (fun y => f y * U y) μ :=
  hf.mul_bdd U.continuous.aestronglyMeasurable (Eventually.of_forall U.norm_coe_le_norm)

namespace World

variable (w : World d G Y μ)

private def factor (h : G) (j k : Ind d) : C(Y, ℝ) where
  toFun y := ∏ t : Fin d.d, w.A h y (basis (j t)) (k t)
  continuous_toFun := by
    apply continuous_finsetProd
    intro t _
    exact (PiLp.continuous_apply 2 (fun _ : I d => ℝ) (k t)).comp
      ((w.A_cont h).eval_const (basis (j t)))

private theorem pull_integrable (h : G) {v : Y → Tensor d}
    (hv : ∀ k, Integrable (fun y => v y k) μ) (j : Ind d) :
    Integrable (fun y => pull (w.A h y) (v (w.T h y)) j) μ := by
  unfold pull
  apply integrable_finsetSum
  intro k _
  simpa only [factor, ContinuousMap.coe_mk, mul_comm] using
    mul_test (w.integrable_comp h (hv k)) (w.factor h j k)

private theorem pull_integral (h : G) {v : Y → Tensor d}
    (hv : ∀ k, Integrable (fun y => v y k) μ) (j : Ind d) (U : C(Y, ℝ)) :
    (∫ y, pull (w.A h y) (v (w.T h y)) j * U y ∂μ) =
      ∑ k : Ind d, ∫ z, v z k * shifted w h j k U z ∂μ := by
  calc
    _ = ∫ y, ∑ k : Ind d, v (w.T h y) k * (w.factor h j k * U) y ∂μ := by
      apply integral_congr_ae
      refine Eventually.of_forall fun y => ?_
      simp only [pull, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [ContinuousMap.mul_apply, mul_left_comm, ← mul_assoc]
      rfl
    _ = _ := by
      rw [integral_finsetSum _ (fun k _ => mul_test (w.integrable_comp h (hv k))
        (w.factor h j k * U))]
      exact Finset.sum_congr rfl fun k _ => w.integral_change h (hv k) (w.factor h j k * U)

end World

variable [T2Space Y] [SecondCountableTopology Y] [IsFiniteMeasure μ]

private theorem covar_of_tests (w : World d G Y μ) (h : G) {f g v : Y → Tensor d}
    (hf : ∀ j, Integrable (fun y => f y j) μ)
    (hg : ∀ j, Integrable (fun y => g y j) μ)
    (hv : ∀ j, Integrable (fun y => v y j) μ)
    (ht : ∀ (j : Ind d) (U : C(Y, ℝ)),
      (∫ y, f y j * U y ∂μ) - (∫ y, g y j * U y ∂μ) =
        ∑ k : Ind d, ∫ z, v z k * shifted w h j k U z ∂μ) :
    ∀ᵐ y ∂μ, f y = g y + pull (w.A h y) (v (w.T h y)) := by
  have he (j : Ind d) :
      (fun y => f y j - g y j) =ᵐ[μ] fun y => pull (w.A h y) (v (w.T h y)) j := by
    refine A_unique ((hf j).sub (hg j)) (w.pull_integrable h hv j) ?_
    intro U
    simp only [sub_mul]
    rw [integral_sub (mul_test (hf j) U) (mul_test (hg j) U), ht j U,
      w.pull_integral h hv j U]
  filter_upwards [ae_all_iff.mpr he] with y hy
  ext j
  exact sub_eq_iff_eq_add'.mp (hy j)

variable {w : World d G Y μ} {a : G →* Maps d} {T : Theory w a}

/-- Continuous scalar tests recover each tensor coordinate of the cocycle.
The uniformly Lipschitz remainder contributes zero in the empirical limit. -/
theorem Values.V_mul (v : Values T) (g h : G) (i : Fin d.p) (b : G) :
    ∀ᵐ y ∂μ, v.V (g*h) i y b =
      v.V h i y b + pull (w.A h y) (v.V g i (w.T h y) (b*h⁻¹)) := by
  refine covar_of_tests w h (f := fun y => v.V (g*h) i y b)
    (g := fun y => v.V h i y b) (v := fun y => v.V g i y (b*h⁻¹))
    (v.integrable (g*h) i b) (v.integrable h i b) (v.integrable g i (b*h⁻¹)) ?_
  intro j U
  obtain ⟨L, hl, ht⟩ := empirical T.uniform T.stable T.move g h i b j U
  have hleft := (v.pair (g*h) i b j U).sub (v.pair h i b j U)
  have hsum := tendsto_finsetSum Finset.univ
    (f := fun k m => ∫ x, form (a g m) x k * T.U i (b*h⁻¹) (shifted w h j k U) m x)
    (fun k _ => v.pair g i (b*h⁻¹) k (shifted w h j k U))
  have hweak := (T.weak i b U L hl).mono_left Nat.hyperfilter_le_atTop
  have hright := hsum.add hweak
  exact (tendsto_nhds_unique hleft (hright.congr (fun m => (ht m).symm))).trans (add_zero _)

end HTOrbit.R
