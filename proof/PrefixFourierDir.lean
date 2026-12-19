import PrefixSpan
/-!
# Commuting directional derivatives with the finite multiplier

Uniform boundedness in C^r follows from the same estimate in C^0.
The constant is independent of the derivative order.
-/
noncomputable section
namespace HaefligerThurston.Prefix.Phase
open MeasureTheory Smooth Evaluation Finset
open scoped Topology ContDiff RealInnerProductSpace ComplexConjugate
variable {ι : Type} [Fintype ι] [DecidableEq ι] {T M : ℝ} {f : Space ι → ℂ}

def dirC (v : Space ι) (f : Space ι → ℂ) := ⇑((ContinuousLinearMap.apply ℝ ℂ) v) ∘ fderiv ℝ f

omit [DecidableEq ι] in
lemma dirC_smooth (hf : ContDiff ℝ ∞ f) (v : Space ι) : ContDiff ℝ ∞ (dirC v f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

omit [DecidableEq ι] in
lemma dirC_norm (hf : ContDiff ℝ ∞ f) {v : Space ι} (hv : ‖v‖ = 1) (x : Space ι) (r : ℕ) :
    ‖iteratedFDeriv ℝ r (dirC v f) x‖ ≤ ‖iteratedFDeriv ℝ (r+1) f x‖ := by
  have h : ‖(ContinuousLinearMap.apply ℝ ℂ) v‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro g
    exact (g.le_opNorm v).trans_eq (by rw [hv,mul_one,one_mul])
  rw [←norm_iteratedFDeriv_fderiv]
  apply (((ContinuousLinearMap.apply ℝ ℂ) v).norm_iteratedFDeriv_comp_left
    ((hf.fderiv_right (m:=∞) (by simp)).contDiffAt) (by simp)).trans
  exact mul_le_of_le_one_left (norm_nonneg _) h

omit [DecidableEq ι] in
lemma char_dir (k v x : Space ι) : dirC v (char k) x = char k x * differential k v := by
  unfold dirC;rw [char_deriv];rfl

omit [DecidableEq ι] in
lemma diff_neg (k v : Space ι) : differential (-k) v = -differential k v := by
  change Complex.I * (↑(2*Real.pi*⟪-k,v⟫):ℂ) = -(Complex.I * (↑(2*Real.pi*⟪k,v⟫):ℂ))
  rw [inner_neg_left,mul_neg,Complex.ofReal_neg,mul_neg]

lemma coeff_dir (hf : ContDiff ℝ ∞ f) (hp : Periodic (standard ι) f) (v : Space ι) (m : ι → ℤ) :
    coeff (dirC v f) m = differential (freq m) v * coeff f m := by
  let F := char (-freq m)
  have hs : ContDiff ℝ ∞ F := char_smooth _
  have he : Periodic (standard ι) F := by unfold F;rw [←neg_freq];exact (freq_dual _).per
  have e := derivative_zero volume (hs.mul hf) (show Periodic (standard ι) (F*f) from
    fun a x => congrArg₂ (· * ·) (he a x) (hp a x)) v
  let U := fun x => F x * dirC v f x
  let V := fun x => differential (freq m) v * (F x * f x)
  have hu : Continuous U := hs.continuous.mul (dirC_smooth hf v).continuous
  have hw : Continuous V := continuous_const.mul (hs.continuous.mul hf.continuous)
  have hd : (fun x => fderiv ℝ (F*f) x v) = fun x => U x - V x := by
    funext x
    rw [fderiv_mul (hs.differentiable (by simp) x) (hf.differentiable (by simp) x)]
    change F x * dirC v f x + f x * dirC v (char (-freq m)) x = _
    rw [char_dir,diff_neg];unfold U V F; ring
  change (∫ x in Blend.cell ι, fderiv ℝ (F*f) x v) = 0 at e
  rw [hd,integral_sub (Blend.integrable hu) (Blend.integrable hw)] at e
  change (∫ x in Blend.cell ι, U x) = _
  apply (sub_eq_zero.mp e).trans
  exact integral_const_mul _ _

lemma Cutoff.dir (P : Cutoff ι T) (hf : ContDiff ℝ ∞ f) (hp : Periodic (standard ι) f)
    (v : Space ι) :
    dirC v (P.truncate f) = P.truncate (dirC v f) := by
  apply coeff_unique (dirC_smooth (P.smooth f) v).continuous (P.smooth _).continuous
    ((P.periodic f).dir (P.smooth f) v) (P.periodic _)
  intro m
  rw [coeff_dir (P.smooth f) (P.periodic f),P.symbol,P.symbol,coeff_dir hf hp]
  ring

namespace Blend

theorem bounded (ht : 1 ≤ T) (hf : ContDiff ℝ ∞ f) (hp : Periodic (standard ι) f) (r : ℕ)
    (hM : ∀ x, ‖iteratedFDeriv ℝ r f x‖ ≤ M) (x : Space ι) :
    ‖iteratedFDeriv ℝ r ((cutoff ι (zero_le_one.trans ht)).truncate f) x‖ ≤ cost ι 0 * M := by
  let P := cutoff ι (zero_le_one.trans ht)
  have hm := (norm_nonneg _).trans (hM 0)
  have hc := cost_nonneg ι 0
  induction r generalizing f with
  | zero =>
    simp only [norm_iteratedFDeriv_zero] at hM ⊢
    have e := sharp ht hf.continuous hM x 0
    rwa [norm_iteratedFDeriv_zero,pow_zero,mul_one] at e
  | succ r ih =>
    change ‖iteratedFDeriv ℝ (r+1) (P.truncate f) x‖ ≤ _
    rw [←norm_iteratedFDeriv_fderiv]
    apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
    intro u
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro v hv
    have e := ((ContinuousLinearMap.apply ℝ ℂ) v).iteratedFDeriv_comp_left
      (((P.smooth f).fderiv_right (m:=∞) (by simp)).contDiffAt)
      (show (r:WithTop ℕ∞) ≤ ∞ by simp) (x:=x)
    change iteratedFDeriv ℝ r (dirC v (P.truncate f)) x = _ at e
    rw [P.dir hf hp] at e
    have hh := (iteratedFDeriv ℝ r (P.truncate (dirC v f)) x).le_opNorm u
    rw [e] at hh
    apply hh.trans
    rw [←e]
    exact mul_le_mul_of_nonneg_right (ih (dirC_smooth hf v) (hp.dir hf v)
      (fun y => (dirC_norm hf hv y r).trans (hM y)))
      (Finset.prod_nonneg fun _ _ => norm_nonneg _)

end Blend
end HaefligerThurston.Prefix.Phase
