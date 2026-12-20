import FactorGNPower

/-!
# Gagliardo–Nirenberg interpolation: the adjacent-order estimate

For three normalized derivatives F, G, H in a fixed direction,
∂F = aG and ∂G = bH. An integration by parts with the test power
controls the p-th moment of G by the adjacent moments.
-/

noncomputable section
namespace HaefligerThurston.Factor.GN
open MeasureTheory Real
open scoped ContDiff

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [μ.IsAddHaarMeasure]
  {F G H : X → ℝ} {p : ℝ} {a b : ℝ}

def moment (p : ℝ) (F : X → ℝ) := ∫ x, |F x|^p ∂μ

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [BorelSpace X]
  [μ.IsAddHaarMeasure] in
lemma moment_nn (p : ℝ) (F : X → ℝ) : 0 ≤ moment μ p F :=
  integral_nonneg fun _ => rpow_nonneg (abs_nonneg _) _

omit [NormedSpace ℝ X] [FiniteDimensional ℝ X] in
lemma moment_integrable (hp : 0 < p) (hf : Continuous F) (hk : HasCompactSupport F) :
    Integrable (fun x => |F x|^p) μ :=
  (hf.abs.rpow_const (fun _ => Or.inr hp.le)).integrable_of_hasCompactSupport
    (hk.comp_left (g := fun y => |y|^p) (by simp [zero_rpow hp.ne']))

lemma by_parts (hp : 2 < p) (hf : ContDiff ℝ ∞ F) (hg : ContDiff ℝ ∞ G)
    (hk : HasCompactSupport F) (v : X)
    (h1 : ∀ x, fderiv ℝ F x v = a * G x) (h2 : ∀ x, fderiv ℝ G x v = b * H x) :
    a * moment μ p G =
      ∫ x, -((p-1)*b) * (F x * |G x|^(p-2) * H x) ∂μ := by
  let W := test p ∘ G
  have hd (x : X) : HasFDerivAt W (((p-1)*|G x|^(p-2)) • fderiv ℝ G x) x :=
    (test_deriv hp _).comp_hasFDerivAt _ (hg.differentiable (by simp) x).hasFDerivAt
  have hw : Continuous W := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hDw : Continuous (fderiv ℝ W) := by
    rw [show fderiv ℝ W = fun x => ((p-1)*|G x|^(p-2)) • fderiv ℝ G x from
      funext fun x => (hd x).fderiv]
    exact (continuous_const.mul
      (hg.continuous.abs.rpow_const (fun _ => Or.inr (by linarith)))).smul
        (hg.continuous_fderiv (by simp))
  have hi : Integrable (fun x => fderiv ℝ F x v * W x) μ :=
    ((hf.continuous_fderiv (by simp)).eval_const v |>.mul hw).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_right (Kernel.dir_support hk v))
  have hj : Integrable (fun x => F x * fderiv ℝ W x v) μ :=
    (hf.continuous.mul (hDw.eval_const v)).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_right hk)
  have hl : Integrable (fun x => F x * W x) μ :=
    (hf.continuous.mul hw).integrable_of_hasCompactSupport (HasCompactSupport.mul_right hk)
  have he := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hi hj hl
    (fun x _ => hf.differentiable (by simp) x) (fun x _ => (hd x).differentiableAt)
  have hleft (x) : fderiv ℝ F x v * W x = a * |G x|^p := by
    rw [h1,mul_assoc]; exact congrArg _ (mul_test hp _)
  have hright (x) : F x * fderiv ℝ W x v = (p-1)*b * (F x * |G x|^(p-2) * H x) := by
    rw [(hd x).fderiv,smul_apply,smul_eq_mul,h2]; ring
  simp_rw [hleft,hright] at he
  rw [integral_const_mul,integral_const_mul] at he
  rw [integral_const_mul,neg_mul]
  unfold moment
  linarith only [he]

lemma adjacent {m j : ℕ} (hj : 0 < j) (hj' : j < m) (hb : 0 ≤ b)
    (hf : ContDiff ℝ ∞ F) (hg : ContDiff ℝ ∞ G) (hh : ContDiff ℝ ∞ H)
    (hk : HasCompactSupport F) (hl : HasCompactSupport G) (hr : HasCompactSupport H)
    (v : X) (h1 : ∀ x, fderiv ℝ F x v = a * G x) (h2 : ∀ x, fderiv ℝ G x v = b * H x)
    (hs : j = 1 → ∀ x, |F x| ≤ 1) :
    a * moment μ (power m j) G ≤ (power m j-1)*b *
      (weight m (j-1) * moment μ (power m (j-1)) F +
      (1-2*weight m j) * moment μ (power m j) G +
      weight m (j+1) * moment μ (power m (j+1)) H) := by
  let p := power m j
  have hp : 2 < p := (interior hj hj').1
  have hm := hj.trans hj'
  have hF := (moment_integrable μ (power_pos hm (j-1)) hf.continuous hk).const_mul (weight m (j-1))
  have hG := (moment_integrable μ (power_pos hm j) hg.continuous hl).const_mul (1-2*weight m j)
  have hH := (moment_integrable μ (power_pos hm (j+1)) hh.continuous hr).const_mul (weight m (j+1))
  let W := fun x => weight m (j-1) * |F x|^power m (j-1) +
    (1-2*weight m j) * |G x|^power m j + weight m (j+1) * |H x|^power m (j+1)
  have hW : Integrable W μ := (hF.add hG).add hH
  have he : (∫ x, W x ∂μ) =
      weight m (j-1) * moment μ (power m (j-1)) F +
      (1-2*weight m j) * moment μ (power m j) G +
      weight m (j+1) * moment μ (power m (j+1)) H := by
    have hFG : Integrable (fun x => weight m (j-1) * |F x|^power m (j-1) +
        (1-2*weight m j) * |G x|^power m j) μ := hF.add hG
    unfold W moment
    rw [integral_add hFG hH, integral_add hF hG, integral_const_mul,
      integral_const_mul, integral_const_mul]
  have hq : 0 ≤ (p-1)*b := mul_nonneg (by linarith) hb
  have hpow := hg.continuous.abs.rpow_const (p := p-2) (fun _ => Or.inr (by linarith))
  have hprod : Integrable (fun x => F x * |G x|^(p-2) * H x) μ :=
    ((hf.continuous.mul hpow).mul hh.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_right (HasCompactSupport.mul_right hk))
  rw [by_parts μ hp hf hg hk v h1 h2, ← he, ← integral_const_mul]
  apply integral_mono (hprod.const_mul _) (hW.const_mul _)
  intro x
  have h := three hj hj' (F x) (G x) (H x) (fun h => hs h x)
  have h0 : -(F x * |G x|^(p-2) * H x) ≤ W x := by
    apply (neg_le_abs _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (rpow_nonneg (abs_nonneg _) _)]
    exact h
  simpa only [neg_mul,mul_neg] using mul_le_mul_of_nonneg_left h0 hq

end HaefligerThurston.Factor.GN
