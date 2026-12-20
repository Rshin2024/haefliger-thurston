import Orbit.Base
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-! A scalar integration-by-parts bound at a small displacement. -/
noncomputable section
namespace HTOrbit
open MeasureTheory Filter Set Metric Critical
open scoped ContDiff Topology
variable {d : Shape}
namespace Jac
open Real
variable {f : E d → ℝ}

def gate (t x : ℝ) : ℝ := t * Real.arctan (t⁻¹ * x)

theorem gate_abs {t : ℝ} (ht : 0 < t) (x : ℝ) :
    |gate t x| ≤ 2 * t := by
  have h : |Real.arctan (t⁻¹ * x)| ≤ 2 :=
    abs_le.mpr ⟨by linarith [Real.neg_pi_div_two_lt_arctan (t⁻¹ * x),Real.pi_le_four],
      by linarith [Real.arctan_lt_pi_div_two (t⁻¹ * x),Real.pi_le_four]⟩
  unfold gate
  rw [abs_mul, abs_of_pos ht, mul_comm]
  exact mul_le_mul_of_nonneg_right h ht.le

theorem gate_diff {t : ℝ} (ht : 0 < t) {x : E d} (hf : DifferentiableAt ℝ f x) (v : E d) :
    fderiv ℝ (gate t ∘ f) x v = (1/(1 + (t⁻¹ * f x)^2)) * fderiv ℝ f x v := by
  have h := ((hf.hasFDerivAt.const_mul t⁻¹).arctan.const_mul t).fderiv
  unfold gate Function.comp
  rw [h]
  simp only [smul_apply,smul_eq_mul]
  calc
    _ = (t * t⁻¹) * ((1 / (1 + (t⁻¹ * f x)^2)) * fderiv ℝ f x v) := by ring
    _ = _ := by rw [mul_inv_cancel₀ ht.ne',one_mul]

private theorem scalar_bound {u a b : ℝ} (hu : 0 < u) (ha : |a| ≤ u^2) :
    |b| ≤ u + 2/u * (1/(1 + ((u^2)⁻¹ * a)^2) * b * b) := by
  have ha' : |(u ^ 2)⁻¹ * a| ≤ 1 := by
    rw [abs_mul,abs_of_pos (by positivity : 0 < (u^2)⁻¹)]
    exact (inv_mul_le_iff₀ (by positivity : 0 < u^2)).mpr (by simpa)
  have he : 1/(1+((u^2)⁻¹*a)^2) ≥ 1/2 := by
    rw [ge_iff_le, le_div_iff₀ (by positivity)]
    nlinarith [sq_abs ((u^2)⁻¹*a),abs_nonneg ((u^2)⁻¹*a)]
  calc
    _ ≤ u + 2/u * ((1/2) * b * b) := by
      field_simp
      nlinarith [sq_nonneg (u-|b|),sq_abs b,sq_nonneg u,sq_nonneg b]
    _ ≤ _ := by
      apply add_le_add le_rfl
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [mul_assoc,mul_assoc]
      exact mul_le_mul_of_nonneg_right he (mul_self_nonneg b)


lemma entry_integral (hf : ContDiff ℝ 2 f) (v : E d)
    (C M u : ℝ) (hu : 0 < u) (hs : tsupport f ⊆ closedBall 0 C)
    (hM : ∀ x, ‖fderiv ℝ (fun z => fderiv ℝ f z v) x v‖ ≤ M)
    (A : Set (E d)) (hA : MeasurableSet A) (hd : ∀ x ∈ A, |f x| ≤ u^2) :
    (∫ x in A, |fderiv ℝ f x v|) ≤
      u * (1 + 4*M) * volume.real (closedBall (0 : E d) C) := by
  let B := closedBall (0 : E d) C
  have hB : IsCompact B := isCompact_closedBall _ _
  have hfs : HasCompactSupport f := hB.of_isClosed_subset (isClosed_tsupport _) hs
  let g : E d → ℝ := fun x => fderiv ℝ f x v
  let l := gate (u^2) ∘ f
  have hfs' : ∀ x, DifferentiableAt ℝ f x := hf.differentiable (by norm_num)
  have hg : ContDiff ℝ 1 g :=
    (hf.fderiv_right (m:=1) (by norm_num)).clm_apply contDiff_const
  have hl : ContDiff ℝ 1 l := by
    have r := hf.of_le (show (1:ℕ∞ω) ≤ 2 by norm_num)
    exact contDiff_const.mul (Real.contDiff_arctan.comp (contDiff_const.mul r))
  have hc : HasCompactSupport g := hfs.fderiv_apply ℝ v
  have gd := hg.differentiable one_ne_zero
  have ld := hl.differentiable one_ne_zero
  let F := fun x => fderiv ℝ l x v * g x
  let H := fun x => l x * fderiv ℝ g x v
  have iF : Integrable F volume :=
    (((hl.continuous_fderiv (by simp)).clm_apply continuous_const).mul hg.continuous).integrable_of_hasCompactSupport
      hc.mul_left
  have iH : Integrable H volume :=
    (hl.continuous.mul ((hg.continuous_fderiv (by simp)).clm_apply continuous_const)).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ v).mul_left
  have iG : Integrable (fun x => l x * g x) volume :=
    (hl.continuous.mul hg.continuous).integrable_of_hasCompactSupport hc.mul_left
  have hi : (∫ x, H x) = -(∫ x, F x) :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (f:=l) (g:=g) (v:=v)
      iF iH iG (fun x _ => ld x) (fun x _ => gd x)
  have hfb : (∫ x, F x) ≤ (2*u^2*M) * volume.real B := by
    have z : ∀ x ∉ B, H x = 0 := by
      intro x hx
      have nx : x ∉ tsupport f := fun h => hx (hs h)
      have e : f x = 0 := by
        by_contra e
        exact nx (subset_tsupport f e)
      simp [H,l,gate,e]
    have ie : (∫ x, H x) = (∫ x in B, H x) := by
      rw [← integral_indicator hB.measurableSet,indicator_eq_self.2 (fun x h => by
        by_contra ho
        exact h (z x ho))]
    apply le_trans (show _ ≤ |∫ x, H x| by rw [hi,abs_neg]; exact le_abs_self _)
    rw [← Real.norm_eq_abs, ie]
    apply norm_setIntegral_le_of_norm_le_const hB.measure_lt_top
    intro x _
    rw [show H x = l x * fderiv ℝ g x v from rfl,norm_mul,Real.norm_eq_abs]
    exact mul_le_mul (gate_abs (by positivity) _) (hM x) (norm_nonneg _) (by positivity)
  have iB : Integrable (B.indicator (fun _ => u)) volume :=
    (integrableOn_const hB.measure_lt_top.ne).integrable_indicator hB.measurableSet
  have iA := (hg.continuous.abs.integrable_of_hasCompactSupport hc.abs (μ:=volume)).indicator hA
  have hb' := iF.const_mul (2/u)
  have HH : ∀ x, F x = 1/(1 + ((u^2)⁻¹ * f x)^2) * g x * g x := by
    intro x
    dsimp only [F,l,g]
    rw [gate_diff (by positivity) (hfs' x)]
  have cmp : A.indicator (fun x => |g x|) ≤
      B.indicator (fun _ => u) + fun x => 2/u * F x := by
    intro x
    rw [Pi.add_apply,HH]
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx]
      by_cases ha : x ∈ A
      · rw [indicator_of_mem ha]
        exact scalar_bound hu (hd x ha)
      rw [indicator_of_notMem ha,mul_assoc _ (g x) (g x)]
      have := mul_self_nonneg (g x)
      positivity
    · have e : g x = 0 := by
        unfold g
        rw [fderiv_of_notMem_tsupport ℝ (fun h => hx (hs h))]
        rfl
      simp [Set.indicator,hx,e]
  rw [←integral_indicator hA]
  refine le_trans (integral_mono iA (iB.add hb') cmp) ?_
  simp only [Pi.add_apply]
  rw [integral_add iB hb',integral_indicator hB.measurableSet,setIntegral_const,
      smul_eq_mul,integral_const_mul]
  apply le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hfb (by positivity : 0 ≤ 2/u)))
  change volume.real B * u + _ ≤ _
  unfold B
  field_simp
  exact le_of_eq (by ring)
end Jac
end HTOrbit
