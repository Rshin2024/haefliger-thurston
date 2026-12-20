import Family.RCurl
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Oscillatory curl bound on one compactly supported cell. -/

noncomputable section
namespace HTFamily
open MeasureTheory
open scoped ContDiff

variable {d : ℕ}

namespace Single

private def bracket (f B w : Scalar d) (j k : I d) (y : E d) : ℝ :=
  w y * (fderiv ℝ f y (basis j) * fderiv ℝ B y (basis k) -
         fderiv ℝ f y (basis k) * fderiv ℝ B y (basis j))

private lemma bracket_off (f B w : Scalar d) (j k : I d) (y : E d) (hy : y ∉ tsupport B) :
    bracket f B w j k y = 0 := by
  have h0 : fderiv ℝ B y = 0 := image_eq_zero_of_notMem_tsupport
    (fun h => hy (tsupport_fderiv_subset ℝ h))
  simp [bracket, h0]

private lemma bracket_integrable {f B w : Scalar d} (hf : ContDiff ℝ 1 f)
    (hB : ContDiff ℝ 1 B) (hcs : HasCompactSupport B) (hw : Continuous w) (j k : I d) :
    Integrable (bracket f B w j k) := by
  have hdf := hf.continuous_fderiv (by simp)
  have hdB := hB.continuous_fderiv (by simp)
  have hc : Continuous (bracket f B w j k) :=
    hw.mul (((hdf.eval_const (basis j)).mul (hdB.eval_const (basis k))).sub
            ((hdf.eval_const (basis k)).mul (hdB.eval_const (basis j))))
  apply hc.integrable_of_hasCompactSupport
  apply hcs.mono'
  intro y hy
  exact by_contra fun h => hy (bracket_off f B w j k y h)

private lemma abs_dir {f : Scalar d} {M : ℝ} (h : ∀ y, ‖fderiv ℝ f y‖ ≤ M)
    (y : E d) (j : I d) : |fderiv ℝ f y (basis j)| ≤ M := by
  rw [← Real.norm_eq_abs]
  apply ((fderiv ℝ f y).le_opNorm _).trans
  simpa [basis, EuclideanSpace.single] using h y

private lemma bracket_bound {f B w : Scalar d} {M L D₀ : ℝ}
    (hdf : ∀ y, ‖fderiv ℝ f y‖ ≤ M) (hdB : ∀ y, ‖fderiv ℝ B y‖ ≤ D₀)
    (hcs : HasCompactSupport B) (hw : ∀ y, |w y| ≤ L) (j k : I d) :
    |∫ y, bracket f B w j k y| ≤ 2 * M * L * D₀ * (volume (tsupport B)).toReal := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (bracket_off f B w j k),
      ← Real.norm_eq_abs]
  apply norm_setIntegral_le_of_norm_le_const hcs.isCompact.measure_lt_top
  intro y _
  have hM := (norm_nonneg _).trans (hdf y)
  have hL := (abs_nonneg _).trans (hw y)
  have ht (a b : I d) : |fderiv ℝ f y (basis a) * fderiv ℝ B y (basis b)| ≤ M * D₀ := by
    rw [abs_mul]
    exact mul_le_mul (abs_dir hdf y a) (abs_dir hdB y b) (abs_nonneg _) hM
  have hsub (a b : ℝ) : |a - b| ≤ |a| + |b| := by
    simpa only [Real.norm_eq_abs] using norm_sub_le a b
  rw [Real.norm_eq_abs, bracket, abs_mul]
  exact (mul_le_mul (hw y) ((hsub _ _).trans (add_le_add (ht j k) (ht k j)))
    (abs_nonneg _) hL).trans_eq (by ring)

private lemma sine_deriv {c : Scalar d} {b : D d}
    (hc : ContDiff ℝ 1 c) (hb : ContDiff ℝ 1 (b : E d → E d))
    (θ : E d) (ρ φ : ℝ) (y : E d) (j : I d) :
    fderiv ℝ (fun x => c x * Real.sin (ρ * inner ℝ θ (b x) + φ)) y (basis j) =
      fderiv ℝ c y (basis j) * Real.sin (ρ * inner ℝ θ (b y) + φ) +
      c y * Real.cos (ρ * inner ℝ θ (b y) + φ) *
        (ρ * trans (fderiv ℝ (b : E d → E d) y) θ j) := by
  have dc := (hc.differentiable one_ne_zero y).hasFDerivAt
  have db := (hb.differentiable one_ne_zero y).hasFDerivAt
  have dphase := (((innerSL ℝ θ).hasFDerivAt.comp y db).const_mul ρ).add_const φ
  have ds := dc.mul dphase.sin
  change fderiv ℝ (c * fun x => Real.sin (ρ * ((innerSL ℝ θ) ∘ b) x + φ)) y (basis j) = _
  rw [ds.fderiv]
  simp [innerSL_apply_apply, trans]
  ring

private lemma rescale {ρ X Y Z U V R : ℝ} (hρ : 0 < ρ) (e : ρ * X = Y - Z)
    (hY : |Y| ≤ U * R) (hZ : |Z| ≤ V * R) :
    |X| ≤ (U + V) / ρ * R := by
  rw [div_mul_eq_mul_div, le_div_iff₀ hρ, add_mul]
  have ht : |ρ * X| ≤ U * R + V * R := by
    rw [e, ← Real.norm_eq_abs]
    apply (norm_sub_le _ _).trans
    simpa only [Real.norm_eq_abs] using add_le_add hY hZ
  rwa [abs_mul, abs_of_pos hρ, mul_comm] at ht

end Single

open Single in
/-- On a single cell the phase derivative contributes the transformed frequency.
The bump derivative gives the second error term. -/
theorem curl_single [NeZero d] {f w c : Scalar d} {b : D d} {M L A D₀ ρ : ℝ}
    (hf : ContDiff ℝ 1 f) (hfM : ∀ y, ‖fderiv ℝ f y‖ ≤ M)
    (hw : ∀ y, |w y| ≤ L) (hwL : ∀ x y, |w x - w y| ≤ L * dist x y)
    (hc : ContDiff ℝ 1 c) (hcs : HasCompactSupport c) (hcA : ∀ y, |c y| ≤ A)
    (hcD : ∀ y, ‖fderiv ℝ c y‖ ≤ D₀) (hb : ContDiff ℝ 1 (b : E d → E d))
    (hρ : 0 < ρ) (θ : E d) (φ : ℝ) (j k : I d) :
    |∫ y, w y * c y * Real.cos (ρ * inner ℝ θ (b y) + φ) *
      (fderiv ℝ f y (basis j) * trans (fderiv ℝ (b : E d → E d) y) θ k -
       fderiv ℝ f y (basis k) * trans (fderiv ℝ (b : E d → E d) y) θ j)| ≤
      (2*M*L*A + 2*M*L*D₀)/ρ * (volume (tsupport c)).toReal := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hfM 0)
  have hL : 0 ≤ L := (abs_nonneg _).trans (hw 0)
  have hwc : Continuous w := by
    apply LipschitzWith.continuous (K := ⟨L, hL⟩)
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq]
    exact hwL x y
  let S : Scalar d := fun y => Real.sin (ρ * inner ℝ θ (b y) + φ)
  let B : Scalar d := c * S
  have hs : ContDiff ℝ 1 S :=
    ((contDiff_const.mul ((innerSL ℝ θ).contDiff.comp hb)).add contDiff_const).sin
  have hB : ContDiff ℝ 1 B := hc.mul hs
  have hBs : HasCompactSupport B := hcs.mul_right
  have hB0 : ∀ y ∉ tsupport c, |B y| = 0 := by
    intro y hy
    simp [B, image_eq_zero_of_notMem_tsupport hy]
  have hBA : (∫ y, |B y|) ≤ A * (volume (tsupport c)).toReal := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hB0]
    apply le_trans (le_abs_self _)
    rw [← Real.norm_eq_abs]
    apply norm_setIntegral_le_of_norm_le_const hcs.isCompact.measure_lt_top
    intro y _
    rw [Real.norm_eq_abs, abs_abs]
    dsimp [B, S]
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans (hcA y)
  have hcurl : |∫ y, bracket f B w j k y| ≤ 2 * M * L * ∫ y, |B y| :=
    integral_curl_le hf hB hBs hM hL hfM hwL j k
  have h1 := hcurl.trans
    (mul_le_mul_of_nonneg_left hBA (show 0 ≤ 2 * M * L by positivity))
  rw [← mul_assoc (2 * M * L) A] at h1
  have hws : ∀ y, |(w * S) y| ≤ L := by
    intro y
    rw [Pi.mul_apply, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans (hw y)
  have h2 := bracket_bound hfM hcD hcs hws j k
  refine rescale hρ ?_ h1 h2
  rw [← integral_const_mul,
      ← integral_sub (bracket_integrable hf hB hBs hwc j k)
        (bracket_integrable hf hc hcs (hwc.mul hs.continuous) j k)]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro y
  have hd (i : I d) : fderiv ℝ B y (basis i) =
      fderiv ℝ c y (basis i) * S y + c y * Real.cos (ρ * inner ℝ θ (b y) + φ) *
        (ρ * trans (fderiv ℝ (b : E d → E d) y) θ i) := sine_deriv hc hb θ ρ φ y i
  simp only [bracket, hd, Pi.mul_apply]
  ring

end HTFamily
