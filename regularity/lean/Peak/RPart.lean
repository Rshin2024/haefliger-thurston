import Peak.RTerm
import Peak.RSingle

/-! A directional curl on a masked cell. The Lipschitz error of the
mask is divided by the phase frequency before summation. -/
noncomputable section
namespace Peak
open MeasureTheory
open scoped ContDiff

variable {d : Shape}

private lemma masked_cost {u ρ M L C : ℝ} (B η : ℝ)
    (hu : 1 ≤ u) (hρ : u^10 ≤ ρ) (hM : 0 ≤ M) (hL : 0 ≤ L) (hC : 0 ≤ C) :
    (2*M*(L + L*B*|η| * ρ)*C + 2*M*L*(C*u^8))/ρ ≤
      4*M*L*C/u^2 + 2*M*L*B*C*|η| := by
  have hp : 0 < u := zero_lt_one.trans_le hu
  have ht : 0 < u^10 := by positivity
  have hr := ht.trans_le hρ
  rw [show 2*M*(L + L*B*|η| * ρ)*C + 2*M*L*(C*u^8) =
        (2*M*L*C + 2*M*L*(C*u^8)) + 2*M*L*B*C*|η| * ρ by ring,
      add_div, mul_div_cancel_right₀ _ hr.ne']
  refine add_le_add ?_ le_rfl
  refine (div_le_div_of_nonneg_left (by positivity) ht hρ).trans ?_
  rw [div_le_div_iff₀ ht (by positivity : 0 < u^2)]
  have h := mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 8) hu)
    (show 0 ≤ 2*M*L*C*u^2 by positivity)
  linarith only [h]

private lemma masked_lip {n : ℕ} {b : D d} {t : Tone d} {w W : Scalar d} {B L η : ℝ}
    (hbB : ∀ x y, dist (b x) (b y) ≤ B * dist x y)
    (hL : 0 ≤ L) (ht : Valid n t) (hw : ∀ y, |w y| ≤ L)
    (hwL : ∀ x y, |w x - w y| ≤ L * dist x y) (hW : ∀ y, |W y| ≤ 1)
    (hWη : ∀ x y, |W x - W y| ≤ η * band n t.band * dist x y) (x y : E d) :
    |w x * W (b x) - w y * W (b y)| ≤ (L + L*B*|η| * t.ρ) * dist x y := by
  have hb : 0 ≤ band n t.band := by unfold band wh; positivity
  have hρ := hb.trans ht.floor
  have h₀ : |W (b x) - W (b y)| ≤ |η| * t.ρ * (B * dist x y) :=
    (hWη _ _).trans (mul_le_mul
      (mul_le_mul (le_abs_self η) ht.floor hb (abs_nonneg _)) (hbB _ _)
      dist_nonneg (by positivity))
  rw [show w x * W (b x) - w y * W (b y) =
      (w x - w y) * W (b x) + w y * (W (b x) - W (b y)) by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_mul]
  refine (add_le_add
    ((mul_le_of_le_one_right (abs_nonneg _) (hW (b x))).trans (hwL x y))
    (mul_le_mul (hw y) h₀ (abs_nonneg _) hL)).trans_eq ?_
  ring

theorem r_term_bound {n : ℕ} {f : Scalar d} {b : D d} {t : Tone d}
    (i : Fin d.p) {w c W : Scalar d} (j k : I d) {M B L C η : ℝ}
    (hf : ContDiff ℝ 1 f) (hfM : ∀ y, ‖fderiv ℝ f y‖ ≤ M)
    (hb : ContDiff ℝ 1 (b : E d → E d)) (hbB : ∀ x y, dist (b x) (b y) ≤ B * dist x y)
    (hM : 0 ≤ M) (hB : 0 ≤ B) (hL : 0 ≤ L) (hC : 0 ≤ C) (ht : Valid n t)
    (hw : ∀ y, |w y| ≤ L) (hwL : ∀ x y, |w x - w y| ≤ L * dist x y)
    (hc : ContDiff ℝ 1 c) (hcs : HasCompactSupport c)
    (hcA : ∀ y, |c y| ≤ C) (hcD : ∀ y, ‖fderiv ℝ c y‖ ≤ C * wh n ^ 8)
    (hW : ∀ y, |W y| ≤ 1) (hWη : ∀ x y, |W x - W y| ≤ η * band n t.band * dist x y) :
    Integrable (rTerm f b t i w c W j k) ∧
      |∫ y, rTerm f b t i w c W j k y| ≤
      (4*M*L*C/(wh n)^2 + 2*M*L*B*C*|η|) * (volume (tsupport c)).toReal := by
  have hu : 1 ≤ wh n := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hp : 0 < wh n := zero_lt_one.trans_le hu
  by_cases hi : i = t.color
  · have hρ : 0 < t.ρ := lt_of_lt_of_le (by positivity) ht.low
    let v : Scalar d := fun x => w x * W (b x)
    have hv (x : E d) : |v x| ≤ L := by
      rw [show v x = w x * W (b x) by rfl, abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hW _)).trans (hw x)
    have hvL : ∀ x y, |v x - v y| ≤ (L + L*B*|η| * t.ρ) * dist x y :=
      masked_lip hbB hL ht hw hwL hW hWη
    have hL' : 0 ≤ L + L*B*|η| * t.ρ := by positivity
    constructor
    · have hvc : Continuous v := by
        apply LipschitzWith.continuous (K := ⟨_, hL'⟩)
        apply LipschitzWith.of_dist_le_mul
        intro x y
        rw [Real.dist_eq]
        exact hvL x y
      have hq (l : I d) : Continuous (fun y => rQ b t.θ y l) :=
        continuous_const.inner ((hb.continuous_fderiv (by simp)).clm_apply continuous_const)
      have hcos : Continuous (fun y => t.eval i (b y)) := by
        simp only [Tone.eval, hi, ↓reduceIte]
        exact Real.continuous_cos.comp ((continuous_const.mul
          (continuous_const.inner hb.continuous)).add continuous_const)
      have hdf (l : I d) : Continuous (fun y => fderiv ℝ f y (basis l)) :=
        (hf.continuous_fderiv (by simp)).clm_apply continuous_const
      have htC : Continuous (rTerm f b t i w c W j k) :=
        ((hvc.mul hc.continuous).mul hcos).mul
          (((hdf j).mul (hq k)).sub ((hdf k).mul (hq j)))
      apply htC.integrable_of_hasCompactSupport
      exact HasCompactSupport.intro hcs.isCompact fun y hy =>
        by simp [rTerm, image_eq_zero_of_notMem_tsupport hy]
    · simp only [rTerm, Tone.eval, hi, ↓reduceIte]
      exact (curl_single hf hfM hv hvL hL' hc hcs hcA hcD hb hρ t.θ t.phase j k).trans
        (mul_le_mul_of_nonneg_right (masked_cost B η hu ht.low hM hL hC)
          ENNReal.toReal_nonneg)
  · have hzero : rTerm f b t i w c W j k = 0 := by
      funext y
      simp [rTerm, Tone.eval, hi]
    rw [hzero]
    constructor
    · exact integrable_zero _ _ _
    · simp only [Pi.zero_apply, integral_zero, abs_zero]
      positivity

end Peak
