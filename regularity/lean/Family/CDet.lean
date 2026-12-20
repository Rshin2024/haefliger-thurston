import Family.Base
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-! Positivity of the Jacobian and the logarithmic chain rule. -/

noncomputable section
namespace HTFamily

open Filter Metric
open scoped ContDiff Topology

theorem jac_mul {d : ℕ} [NeZero d] {C C' : ℝ} {f g : D d} (hf : ctrl C f) (hg : ctrl C' g) (x : E d) :
    jac (f*g) x = jac f (g x) * jac g x := by
  change (fderiv ℝ ((f : E d → E d) ∘ (g : E d → E d)) x).det =
    (fderiv ℝ (f : E d → E d) (g x)).det * (fderiv ℝ (g : E d → E d) x).det
  rw [fderiv_comp x (hf.1.regular.differentiable (by simp) _)
    (hg.1.regular.differentiable (by simp) _)]
  exact LinearMap.det_comp _ _

variable {d : ℕ} [NeZero d]

theorem ctrl.det_ne_zero {f : D d} {C : ℝ} (hf : ctrl C f) (x : E d) :
    jac f x ≠ 0 := by
  have hb : ctrl C f⁻¹ := ⟨hf.2, by simpa using hf.1⟩
  have hcomp := jac_mul hb hf x
  have hi : jac (1 : D d) x = 1 := by
    change (fderiv ℝ (id : E d → E d) x).det = 1
    rw [fderiv_id]
    exact LinearMap.det_id
  intro hzero
  rw [inv_mul_cancel, hi, hzero, mul_zero] at hcomp
  exact one_ne_zero hcomp

theorem ctrl.det_pos {f : D d} {C : ℝ} (hf : ctrl C f) (x : E d) :
    0 < jac f x := by
  have hc : Continuous (jac f) :=
    ContinuousLinearMap.continuous_det.comp (hf.1.regular.continuous_fderiv (by simp))
  obtain ⟨y, hy⟩ := NormedSpace.exists_lt_norm ℝ (E d) C
  have hy' : y ∈ (closedBall (0 : E d) C)ᶜ := by simpa [Metric.mem_closedBall] using hy
  have hloc : (f : E d → E d) =ᶠ[𝓝 y] id :=
    (isClosed_closedBall.isOpen_compl.eventually_mem hy').mono (fun z hz => hf.1.supp z hz)
  have hpos : 0 ≤ jac f y := by
    rw [jac, hloc.fderiv_eq, fderiv_id,
      show (ContinuousLinearMap.id ℝ (E d)).det = 1 from LinearMap.det_id]
    exact zero_le_one
  by_contra! hx
  obtain ⟨z,hz⟩ := intermediate_value_univ x y hc ⟨hx, hpos⟩
  exact hf.det_ne_zero z hz

theorem uniformD.det_pos {g : Maps d} (hg : uniformD g) (n : ℕ) (x : E d) :
    0 < jac (g n) x := by
  obtain ⟨_, _, h⟩ := hg
  exact (h n).det_pos x

private theorem det_contDiff (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (n : ℕ) :
    ContDiff ℝ n (fun L : V →L[ℝ] V => L.det) := by
  classical
  let b := Module.finBasis ℝ V
  change ContDiff ℝ n (fun L : V →L[ℝ] V => LinearMap.det L.toLinearMap)
  simp_rw [← LinearMap.det_toMatrix b, _root_.Matrix.det_apply']
  apply ContDiff.sum
  intro σ _
  apply ContDiff.mul contDiff_const
  apply contDiff_prod
  intro i _
  let a : (V →L[ℝ] V) →ₗ[ℝ] ℝ := {
    toFun := fun L => LinearMap.toMatrix b b L.toLinearMap (σ i) i
    map_add' := by intros; simp
    map_smul' := by intros; simp }
  exact a.toContinuousLinearMap.contDiff

theorem ctrl.log_regular {f : D d} {C : ℝ} (hf : ctrl C f) :
    ContDiff ℝ d (fun y => Real.log |jac f y|) := by
  have hF : ContDiff ℝ d (fderiv ℝ (f : E d → E d)) :=
    hf.1.regular.fderiv_right (by simp)
  have hd : ContDiff ℝ d (jac f) := (det_contDiff (E d) d).comp hF
  simp only [Real.log_abs]
  exact hd.log hf.det_ne_zero

theorem logJac_mul {C C' : ℝ} {f g : D d} (hf : ctrl C f) (hg : ctrl C' g) :
    (fun y => Real.log |jac (f*g) y|) =
      (fun y => Real.log |jac f y|) ∘ g + (fun y => Real.log |jac g y|) := by
  funext y
  simp only [Pi.add_apply, Function.comp_apply, jac_mul hf hg, abs_mul]
  exact Real.log_mul (abs_ne_zero.mpr (hf.det_ne_zero _))
    (abs_ne_zero.mpr (hg.det_ne_zero _))

end HTFamily
