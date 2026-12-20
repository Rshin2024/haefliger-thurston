import Orbit.RBase
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Continuous weights for a single coordinate of the transformed test. -/
noncomputable section
namespace HTOrbit.R
open MeasureTheory

variable {d : Shape} {G Y : Type} [Group G] [TopologicalSpace Y] [MeasurableSpace Y]
  {μ : Measure Y}

/-- The inverse Jacobian is evaluated at the new point, and the matrix
entries and old profile at its inverse translate. -/
def shifted (w : World d G Y μ) (h : G) (j k : Ind d) (W : C(Y,ℝ)) : C(Y,ℝ) where
  toFun z := (w.A h⁻¹ z).det *
    ((∏ t : Fin d.d, (w.A h (w.T h⁻¹ z) (basis (j t))) (k t)) * W (w.T h⁻¹ z))
  continuous_toFun := by
    apply (ContinuousLinearMap.continuous_det.comp (w.A_cont h⁻¹)).mul
    refine Continuous.mul ?_ (W.continuous.comp (w.T_cont h⁻¹))
    apply continuous_finsetProd
    intro t _
    exact (PiLp.continuous_apply 2 (fun _ : I d => ℝ) (k t)).comp
      (((w.A_cont h).comp (w.T_cont h⁻¹)).clm_apply continuous_const)

theorem shifted_apply (w : World d G Y μ) (h : G) (j k : Ind d) (W : C(Y,ℝ)) (z : Y) :
    shifted w h j k W z = (w.A h⁻¹ z).det *
      ((∏ t : Fin d.d, (w.A h (w.T h⁻¹ z) (basis (j t))) (k t)) * W (w.T h⁻¹ z)) := rfl

/-- The exact transformation law for each sampled scalar probe. -/
def EmpLaw (w : World d G Y μ) (a : G →* Maps d)
    (U : Fin d.p → G → C(Y,ℝ) → Weight d) : Prop :=
  ∀ (i : Fin d.p) (b h : G) (j k : Ind d) (W : C(Y,ℝ)) (m : ℕ) (y : E d),
    U i (b*h⁻¹) (shifted w h j k W) m y =
      jac (a h⁻¹ m) y *
        ((∏ t : Fin d.d, (fderiv ℝ (a h m : E d → E d) (a h⁻¹ m y) (basis (j t))) (k t)) *
          U i b W m (a h⁻¹ m y))

end HTOrbit.R
