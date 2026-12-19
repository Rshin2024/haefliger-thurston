import PrefixFourierTail
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Real.Pi.Bounds
/-!
# All Fréchet derivatives of one character
-/
noncomputable section
namespace HaefligerThurston.Prefix.Phase
open Smooth
open scoped Topology ContDiff RealInnerProductSpace
variable {ι : Type} [Fintype ι]

lemma char_norm (k x : Space ι) : ‖char k x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma char_smooth (k : Space ι) : ContDiff ℝ ∞ (char k) := by
  have h : ContDiff ℝ ∞ (fun x : Space ι => 2*Real.pi*⟪k,x⟫) :=
    (contDiff_const (c:=2*Real.pi)).mul (innerSL ℝ k).contDiff
  exact ((Complex.ofRealCLM.contDiff.comp h).mul (contDiff_const (c:=Complex.I))).cexp

def differential (k : Space ι) : Space ι →L[ℝ] ℂ :=
  Complex.I • (Complex.ofRealCLM.comp ((2*Real.pi) • (innerSL ℝ k)))

lemma differential_norm (k : Space ι) : ‖differential k‖ ≤ 2*Real.pi*‖k‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  change ‖Complex.I * (↑(2*Real.pi*⟪k,v⟫):ℂ)‖ ≤ _
  rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,norm_mul,
    Real.norm_eq_abs,abs_of_pos (by positivity : 0<2*Real.pi),mul_assoc (2*Real.pi) ‖k‖ ‖v‖]
  exact mul_le_mul_of_nonneg_left (norm_inner_le_norm (𝕜:=ℝ) k v) (by positivity)

lemma char_deriv (k : Space ι) :
    fderiv ℝ (char k) =
      (ContinuousLinearMap.id ℝ ℂ).smulRight (differential k) ∘ char k := by
  funext x
  have h : HasFDerivAt (fun y : Space ι => 2*Real.pi*⟪k,y⟫)
      ((2*Real.pi) • innerSL ℝ k) x :=
    ((innerSL ℝ k).hasFDerivAt).const_mul (2*Real.pi)
  exact ((Complex.ofRealCLM.hasFDerivAt.comp x h).mul_const Complex.I).cexp.fderiv

lemma char_bound (k x : Space ι) (r : ℕ) :
    ‖iteratedFDeriv ℝ r (char k) x‖ ≤ (2*Real.pi*‖k‖)^r := by
  induction r with
  | zero => rw [norm_iteratedFDeriv_zero,char_norm,pow_zero]
  | succ r ih =>
    let T := (ContinuousLinearMap.id ℝ ℂ).smulRight (differential k)
    have ht : ‖T‖ ≤ 2*Real.pi*‖k‖ := by
      apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      intro z
      change ‖z • differential k‖ ≤ _
      rw [norm_smul,mul_comm]
      exact mul_le_mul_of_nonneg_right (differential_norm k) (norm_nonneg _)
    rw [←norm_iteratedFDeriv_fderiv,char_deriv,pow_succ']
    apply (T.norm_iteratedFDeriv_comp_left (char_smooth k).contDiffAt (by simp)).trans
    exact mul_le_mul ht ih (norm_nonneg _) (by positivity)

lemma term_bound (k x : Space ι) (r : ℕ) (c : ℂ) :
    ‖iteratedFDeriv ℝ r (fun y => c * char k y) x‖ ≤ ‖c‖ * (2*Real.pi*‖k‖)^r := by
  change ‖iteratedFDeriv ℝ r (c • char k) x‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply ((char_smooth k).of_le (by simp)).contDiffAt,norm_smul]
  exact mul_le_mul_of_nonneg_left (char_bound _ _ _) (norm_nonneg _)

lemma ratio {d s r : ℕ} (hs : s ≤ d) (hr : r ≤ s) {x C c : ℝ}
    (hx : 1 ≤ x) (hc : 0 ≤ c) (he : |2*Real.pi*x|^d * c ≤ C) :
    c * (2*Real.pi*x)^r ≤ C * (x⁻¹)^(d-s) := by
  have hp : 1 ≤ 2*Real.pi := by linarith [Real.pi_gt_three]
  have ht := one_le_mul_of_one_le_of_one_le hp hx
  have h₁ : c * (2*Real.pi*x)^s * x^(d-s) ≤ C := by
    rw [mul_assoc]
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (zero_le_one.trans hx) (le_mul_of_one_le_left
        (zero_le_one.trans hx) hp) (d-s)) (by positivity : 0 ≤ (2*Real.pi*x)^s)) hc).trans
    rw [←pow_add,Nat.add_sub_of_le hs,mul_comm]
    rwa [abs_of_pos (by positivity : 0<2*Real.pi*x)] at he
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht hr) hc).trans
  rw [inv_pow,←div_eq_mul_inv,le_div_iff₀ (by positivity)]
  exact h₁

end HaefligerThurston.Prefix.Phase
