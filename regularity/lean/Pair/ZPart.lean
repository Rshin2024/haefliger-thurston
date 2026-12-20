import Pair.ZDefs
import Pair.ZSingle

/-! Control the masked curl of a single tone using its band and unnormalized frequency. -/
noncomputable section
namespace HTPair
open MeasureTheory
open scoped ContDiff

variable {d : Shape}

private lemma z_masked_cost {u ρ M B C : ℝ} (η : ℝ)
    (hu : 0 < u) (hρ : u^10 ≤ ρ) (hM : 0 ≤ M) (hB : 0 ≤ B) (hC : 0 ≤ C) :
    (2*M*(|η| * ρ)*C + 2*M*B*(C*u^8))/ρ ≤
      2*M*B*C/u^2 + 2*M*C*|η| := by
  have ht : 0 < u^10 := pow_pos hu _
  have hr := ht.trans_le hρ
  rw [add_comm (2*M*(|η| * ρ)*C), add_div,
      show 2*M*(|η| * ρ)*C = 2*M*C*|η| * ρ by ring, mul_div_cancel_right₀ _ hr.ne']
  refine add_le_add ?_ le_rfl
  refine (div_le_div_of_nonneg_left (by positivity) ht hρ).trans_eq ?_
  rw [div_eq_div_iff ht.ne' (pow_pos hu 2).ne']
  ring

theorem z_term_bound {n : ℕ} {f : Scalar d} {b : D d} {t : Tone d}
    (i : Fin d.p) {w c : Scalar d} (j k : I d) {M B C η : ℝ}
    (hf : ContDiff ℝ 1 f) (hfM : ∀ y, ‖fderiv ℝ f y‖ ≤ M)
    (hb : ContDiff ℝ 1 (b : E d → E d))
    (hM : 0 ≤ M) (hB : 0 ≤ B) (hC : 0 ≤ C) (ht : Valid n t)
    (hc : ContDiff ℝ 1 c) (hcs : HasCompactSupport c)
    (hcA : ∀ y, |c y| ≤ C) (hcD : ∀ y, ‖fderiv ℝ c y‖ ≤ C * wh n ^ 8)
    (hw : ∀ y, |w y| ≤ B) (hwL : ∀ x y, |w x - w y| ≤ η * band n t.band * dist x y) :
    Integrable (zTerm f b t i w c j k) ∧
      |∫ y, zTerm f b t i w c j k y| ≤
      (2*M*B*C/(wh n)^2 + 2*M*C*|η|) * (volume (tsupport c)).toReal := by
  have hu : 0 < wh n := by unfold wh; positivity
  by_cases hi : i = t.color
  · have hband : wh n ^ 10 ≤ band n t.band :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
    have hρ : 0 < band n t.band := (pow_pos hu _).trans_le hband
    have hwL' (x y : E d) : |w x - w y| ≤ |η| * band n t.band * dist x y :=
      (hwL x y).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_abs_self η) hρ.le) dist_nonneg)
    have hL : 0 ≤ |η| * band n t.band := by positivity
    constructor
    · have hwc : Continuous w := by
        apply LipschitzWith.continuous (K := ⟨_, hL⟩)
        apply LipschitzWith.of_dist_le_mul
        intro x y
        rw [Real.dist_eq]
        exact hwL' x y
      have hq (l : I d) : Continuous
          (fun y => trans (fderiv ℝ (b : E d → E d) y) t.q.val l) :=
        continuous_const.inner ((hb.continuous_fderiv (by simp)).clm_apply continuous_const)
      have hcos : Continuous (fun y => t.eval i (b y)) := by
        simp only [Tone.eval, hi, ↓reduceIte]
        exact Real.continuous_cos.comp ((continuous_const.mul
          (continuous_const.inner hb.continuous)).add continuous_const)
      have hdf (l : I d) : Continuous (fun y => fderiv ℝ f y (basis l)) :=
        (hf.continuous_fderiv (by simp)).clm_apply continuous_const
      have htC : Continuous (zTerm f b t i w c j k) :=
        ((hwc.mul hc.continuous).mul hcos).mul
          (((hdf j).mul (hq k)).sub ((hdf k).mul (hq j)))
      apply htC.integrable_of_hasCompactSupport
      exact HasCompactSupport.intro hcs.isCompact fun y hy =>
        by simp [zTerm, image_eq_zero_of_notMem_tsupport hy]
    · have hp : 0 < ‖t.q.val‖ := zero_lt_one.trans_le (norm_freq t.q).1
      have phase (y : E d) : t.ρ * inner ℝ t.θ y = band n t.band * inner ℝ t.q.val y := by
        rw [ht.rad, ht.dir, unit, real_inner_smul_left, mul_assoc, mul_inv_cancel_left₀ hp.ne']
      simp only [zTerm, Tone.eval, hi, ↓reduceIte, phase]
      exact (curl_single hf hfM hw hwL' hL hc hcs hcA hcD hb hρ t.q.val t.phase j k).trans
        (mul_le_mul_of_nonneg_right (z_masked_cost η hu hband hM hB hC) ENNReal.toReal_nonneg)
  · have hzero : zTerm f b t i w c j k = 0 := by
      funext y
      simp [zTerm, Tone.eval, hi]
    rw [hzero]
    constructor
    · exact integrable_zero _ _ _
    · simp only [Pi.zero_apply, integral_zero, abs_zero]
      positivity

end HTPair
