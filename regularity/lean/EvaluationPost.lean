import FactorSeparation
import FactorLocal
import EvaluationNorm
import RapidInverse

/-!
# Compactly supported convolution on smooth displacements

Every derivative of a smooth compactly supported input commutes with
the averaging operator. This file works directly in the Fréchet norms
of Rapid.Size, including the derivative of order zero.
-/
noncomputable section
namespace HaefligerThurston.Post
open MeasureTheory Set Metric Factor.Kernel Rapid
open scoped ContDiff

variable {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : X → E} {A B : ℝ} {m n : ℕ}

lemma size_sub (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (ha : Size f n A) (hb : Size g n B) : Size (f-g) n (A+B) := by
  intro x i hi
  rw [iteratedFDeriv_sub ((hf.of_le (by simp : (i:WithTop ℕ∞) ≤ ∞))) (hg.of_le (by simp)),
    Pi.sub_apply]
  exact (norm_sub_le ..).trans (add_le_add (ha x i hi) (hb x i hi))

lemma size_next (h : Size f (n+1) A) : Size (fderiv ℝ f) n A := fun x => (h x).next

lemma size_down (h : Size f n A) (i : m ≤ n) (l : A ≤ B) : Size f m B :=
  fun x => (h x).mono i l

lemma size_succ (ha : ∀ x, ‖f x‖ ≤ A) (hd : Size (fderiv ℝ f) n A) :
    Size f (n+1) A := by
  intro x i hi
  cases i with
  | zero => rw [norm_iteratedFDeriv_zero];exact ha _
  | succ i => rw [← norm_iteratedFDeriv_fderiv]; exact hd x i (by omega)

variable [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [μ.IsAddHaarMeasure]
  {ρ : X → ℝ}

lemma int_shift (hρ : Continuous ρ) (hk : HasCompactSupport ρ)
    (hf : Continuous f) (N : ℝ) (x : X) :
    Integrable (fun v => ρ v • f (x + N⁻¹ • v)) μ :=
  Continuous.integrable_of_hasCompactSupport (by fun_prop)
    (HasCompactSupport.smul_right (f':=fun v => f (x+N⁻¹ • v)) hk)

theorem has_blur (hρ : Continuous ρ) (hk : HasCompactSupport ρ)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (N : ℝ) (x : X) :
    HasFDerivAt (blur μ N ρ f) (blur μ N ρ (fderiv ℝ f) x) x := by
  let F := fun x v => ρ v • f (x+N⁻¹ • v)
  let G := fun x v => ρ v • fderiv ℝ f (x+N⁻¹ • v)
  have hd := hf.continuous_fderiv (by simp)
  obtain ⟨C,hC⟩ := (hc.fderiv ℝ).exists_bound_of_continuous hd
  have hdiff (x v : X) : HasFDerivAt (fun y => F y v) (G x v) x := by
    have ha : HasFDerivAt (fun y => y + N⁻¹ • v) (ContinuousLinearMap.id ℝ X) x :=
      (hasFDerivAt_id x).add_const _
    have hh := ((hf.differentiable (by simp) _).hasFDerivAt).comp x ha
    rw [ContinuousLinearMap.comp_id] at hh
    exact hh.const_smul (ρ v)
  have hB (v x : X) : ‖G x v‖ ≤ ‖ρ v‖ * C := by
    unfold G;rw [norm_smul];exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F:=F) (F':=G) (bound:=fun v => ‖ρ v‖*C) (s:=univ) Filter.univ_mem
    (Filter.Eventually.of_forall fun y => (int_shift μ hρ hk hf.continuous N y).1)
    (int_shift μ hρ hk hf.continuous N x) (int_shift μ hρ hk hd N x).1
    (Filter.Eventually.of_forall fun v y _ => hB v y)
    ((hρ.integrable_of_hasCompactSupport hk).norm.mul_const C)
    (Filter.Eventually.of_forall fun v y _ => hdiff y v)

lemma fd_blur (hρ : Continuous ρ) (hk : HasCompactSupport ρ)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (N : ℝ) :
    fderiv ℝ (blur μ N ρ f) = blur μ N ρ (fderiv ℝ f) :=
  funext fun x => (has_blur μ hρ hk hf hc N x).fderiv

lemma blur_smooth (hρ : Continuous ρ) (hk : HasCompactSupport ρ)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (N : ℝ) :
    ContDiff ℝ ∞ (blur μ N ρ f) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing E with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun x => (has_blur μ hρ hk hf hc N x).continuousAt
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv, fd_blur μ hρ hk hf hc]
    exact ⟨fun x => (has_blur μ hρ hk hf hc N x).differentiableAt,
      by simp, ih (hf.fderiv_right (m:=∞) (by simp)) (hc.fderiv ℝ)⟩

lemma blur_norm (hρ : Continuous ρ) (hk : HasCompactSupport ρ)
    (hb : ∀ x, ‖f x‖ ≤ B) (N : ℝ) (x : X) :
    ‖blur μ N ρ f x‖ ≤ (∫ v, ‖ρ v‖ ∂μ) * B := by
  unfold blur
  rw [← integral_mul_const]
  apply (norm_integral_le_integral_norm _).trans
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => norm_nonneg _))
    ((hρ.integrable_of_hasCompactSupport hk).norm.mul_const B) ?_
  exact Filter.Eventually.of_forall fun v => (norm_smul ..).le.trans
    (mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _))

end HaefligerThurston.Post
