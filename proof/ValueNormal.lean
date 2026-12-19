import FourierRootSigned
import Mathlib.Analysis.InnerProductSpace.Dual

/-! Any fixed reference chart is allowed at an unrestricted root.
Its first coordinate determines a unit normal by Riesz representation. -/
noncomputable section
namespace HaefligerThurston.Fourier.Root
open Smooth Motion ThinArray Fourier.Vertical
open Placement.Linear (ordinary changed linearMap slots family)
open Placement.Linear.Model
open AffinePlot (Plot)
open Filter Real
open scoped Classical RealInnerProductSpace
variable {ι I F : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {n p : ℕ} {a : Weight I} {X : Stage ι I}
  (e : Space ι ≃L[ℝ] ℝ × F)

def uniform (I : Type) : Charts I (Space ι) F where
  frame _ := e
  C := max 1 (max ‖e.toContinuousLinearMap‖ ‖e.symm.toContinuousLinearMap‖)
  ample := le_max_left _ _
  out _ := (le_max_left ..).trans (le_max_right ..)
  back _ := (le_max_right ..).trans (le_max_right ..)

omit [Nonempty ι] [DecidableEq ι] [FiniteDimensional ℝ F] in
lemma uniform_positive (I : Type) : Motion.Positive (uniform e I) e := by
  intro i
  have h : (e.trans e.symm).toLinearEquiv.toLinearMap = LinearMap.id :=
    LinearMap.ext (fun x => e.symm_apply_apply x)
  change 0 < Motion.det (e.trans e.symm)
  rw [Motion.det,h,LinearMap.det_id]
  exact zero_lt_one

def Points (e : Space ι ≃L[ℝ] ℝ × F) (d : X.allowed) :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ i z, |⟪(d.val.axis i).vector,z⟫| ≤ A * ‖(e z).1‖

omit [Nonempty ι] [DecidableEq ι] [FiniteDimensional ℝ F] in
lemma exists_axis (h : ∀ i, X.axes i = ⊤) : ∃ d : X.allowed, Points e d := by
  let p := (ContinuousLinearMap.fst ℝ ℝ F).comp e.toContinuousLinearMap
  let v := (InnerProductSpace.toDual ℝ (Space ι)).symm p
  have l (z : Space ι) : ⟪v,z⟫ = (e z).1 :=
    InnerProductSpace.toDual_symm_apply
  have t : v ≠ 0 := by
    intro hv
    have u := l (e.symm (1,0))
    rw [e.apply_symm_apply,hv,inner_zero_left] at u
    exact zero_ne_one u
  let y : Slot.Axis ι := ⟨‖v‖⁻¹ • v,norm_smul_inv_norm t⟩
  have m (i) : y.vector ∈ X.axes i := h i ▸ Submodule.mem_top
  let d : X.allowed := ⟨⟨fun _ => y,fun i => X.passive i _ (m i)⟩,m⟩
  refine ⟨d,‖v‖⁻¹,by positivity,?_⟩
  intro i z
  change |⟪‖v‖⁻¹ • v,z⟫| ≤ _
  rw [real_inner_smul_left,l,abs_mul,abs_of_nonneg (by positivity : 0≤‖v‖⁻¹),Real.norm_eq_abs]

end HaefligerThurston.Fourier.Root
