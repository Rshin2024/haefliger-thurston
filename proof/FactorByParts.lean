import FactorKernel
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The smoothing gain by directional integration by parts

Move an arbitrary ordered list of directional derivatives off the input.
Each transfer costs exactly N. The remaining signed-kernel L² estimate
has a constant depending on the kernel and the directions only.
-/

noncomputable section
namespace HaefligerThurston.Factor.Kernel
open MeasureTheory Set
open scoped ContDiff

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

def dir (v : X) (f : X → E) : X → E := fun x => fderiv ℝ f x v

def derivatives : List X → (X → E) → X → E
  | [], f => f
  | v::t, f => dir v (derivatives t f)

def transfer : List X → (X → ℝ) → X → ℝ
  | [], ρ => ρ
  | v::t, ρ => transfer t (dir v ρ)

lemma dir_cont {f : X → E} (hf : ContDiff ℝ ∞ f) (v : X) : ContDiff ℝ ∞ (dir v f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

lemma dir_support {f : X → E} (hk : HasCompactSupport f) (v : X) :
    HasCompactSupport (dir v f) :=
  (hk.fderiv ℝ).comp_left (g := fun A : X →L[ℝ] E => A v) rfl

lemma derivatives_cont {f : X → E} (hf : ContDiff ℝ ∞ f) (t : List X) :
    ContDiff ℝ ∞ (derivatives t f) := by
  induction t with
  | nil => exact hf
  | cons v t ih => exact dir_cont ih v

lemma transfer_smooth {ρ : X → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hk : HasCompactSupport ρ) (t : List X) :
    ContDiff ℝ ∞ (transfer t ρ) ∧ HasCompactSupport (transfer t ρ) := by
  induction t generalizing ρ with
  | nil => exact ⟨hρ,hk⟩
  | cons v t ih => exact ih (dir_cont hρ v) (dir_support hk v)

variable [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [μ.IsAddHaarMeasure] {N : ℝ} {ρ : X → ℝ} {f : X → E}

lemma blur_dir (hn : 0 < N) (hρ : ContDiff ℝ ∞ ρ) (hk : HasCompactSupport ρ)
    (hf : ContDiff ℝ ∞ f) (v x : X) :
    blur μ N ρ (dir v f) x = (-N) • blur μ N (dir v ρ) f x := by
  let g := fun y => f (x + N⁻¹ • y)
  have hg : ContDiff ℝ ∞ g := by unfold g; fun_prop
  have hd (y : X) : fderiv ℝ g y v = N⁻¹ • dir v f (x + N⁻¹ • y) := by
    have hs : HasFDerivAt (fun z => x + N⁻¹ • z)
        (N⁻¹ • ContinuousLinearMap.id ℝ X) y :=
      ((hasFDerivAt_id y).const_smul N⁻¹).const_add x
    have hc := ((hf.differentiable (by simp) _).hasFDerivAt).comp y hs
    change fderiv ℝ (f ∘ (fun z => x+N⁻¹ • z)) y v = _
    rw [hc.fderiv]
    simp [dir]
  have h1 : Integrable (fun y => fderiv ℝ ρ y v • g y) μ :=
    ((dir_cont hρ v).continuous.smul hg.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.smul_right (dir_support hk v))
  have h2 : Integrable (fun y => ρ y • fderiv ℝ g y v) μ :=
    (hρ.continuous.smul (dir_cont hg v).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.smul_right hk)
  have h3 : Integrable (fun y => ρ y • g y) μ :=
    (hρ.continuous.smul hg.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.smul_right hk)
  have h := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable h1 h2 h3
    (fun y _ => hρ.differentiable (by simp) y) (fun y _ => hg.differentiable (by simp) y)
  simp_rw [hd, smul_comm (ρ _) N⁻¹] at h
  rw [integral_smul] at h
  have hh := congrArg (fun z => N • z) h
  simp only [smul_inv_smul₀ hn.ne', smul_neg] at hh
  rw [neg_smul]
  exact hh

theorem blur_derivatives (hn : 0 < N) (hρ : ContDiff ℝ ∞ ρ) (hk : HasCompactSupport ρ)
    (hf : ContDiff ℝ ∞ f) (t : List X) (x : X) :
    blur μ N ρ (derivatives t f) x =
      ((-N)^t.length) • blur μ N (transfer t ρ) f x := by
  induction t generalizing ρ with
  | nil => simp [derivatives,transfer]
  | cons v t ih =>
    rw [derivatives, blur_dir μ hn hρ hk (derivatives_cont hf t), ih (dir_cont hρ v)
      (dir_support hk v), transfer, List.length_cons, pow_succ', smul_smul]

theorem derivative_gain (hn : 0 < N) (hρ : ContDiff ℝ ∞ ρ) (hk : HasCompactSupport ρ)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (t : List X) :
    Real.sqrt (∫ x, ‖blur μ N ρ (derivatives t f) x‖^2 ∂μ) ≤
      Real.sqrt (kernelCost μ (transfer t ρ)) * N^t.length *
        Real.sqrt (∫ x, ‖f x‖^2 ∂μ) := by
  obtain ⟨hct,hkt⟩ := transfer_smooth hρ hk t
  have hc₀ : 0 ≤ kernelCost μ (transfer t ρ) :=
    mul_nonneg (integral_nonneg fun _ => sq_nonneg _) measureReal_nonneg
  have he := blur_bound μ N hct.continuous hkt hf.continuous hc
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  simp_rw [blur_derivatives μ hn hρ hk hf t, norm_smul, Real.norm_eq_abs, abs_pow,
    abs_neg, abs_of_pos hn, mul_pow]
  rw [integral_const_mul, Real.sq_sqrt hc₀,
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  exact (mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans_eq (by ring)

end HaefligerThurston.Factor.Kernel
