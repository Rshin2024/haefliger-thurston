import Pair.AUnique
import Pair.Profile
import Mathlib.MeasureTheory.Function.L2Space

/-! Continuous scalar tests of the curl equations give pointwise longitudinality. -/
namespace HTPair
open MeasureTheory Filter

theorem z_unique {d : Shape} {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure Y} [IsFiniteMeasure μ] (V : Y → Tensor d)
    (hv : ∀ j, MemLp (fun y => V y j) 2 μ) (ξ : I d → C(Y, ℝ))
    (he : ∀ (l : Ind d) (p : Fin d.d) (j : I d) (W : C(Y, ℝ)),
      (∫ y, V y l * (ξ j * W) y ∂μ) =
        ∫ y, V y (Function.update l p j) * (ξ (l p) * W) y ∂μ) :
    ∀ᵐ y ∂μ, Longitudinal (WithLp.toLp 2 (fun j => ξ j y)) (V y) := by
  have hm (j : I d) : MemLp (ξ j) 2 μ := (ξ j).memLp μ ℝ
  unfold Longitudinal
  refine ae_all_iff.mpr fun l => ae_all_iff.mpr fun p => ae_all_iff.mpr fun j => ?_
  have h : (fun y => V y l * ξ j y) =ᵐ[μ]
      (fun y => V y (Function.update l p j) * ξ (l p) y) := by
    apply A_unique ((hv l).integrable_mul (hm j))
      ((hv (Function.update l p j)).integrable_mul (hm (l p)))
    intro W
    simpa only [Pi.mul_apply, ContinuousMap.mul_apply, mul_assoc] using he l p j W
  filter_upwards [h] with y hy
  change ξ j y * V y l = ξ (l p) y * V y (Function.update l p j)
  exact (mul_comm _ _).trans (hy.trans (mul_comm _ _))

end HTPair
