import Gap.WCore

/-! Localize the projective scalar estimate in both variables.
The input and output cutoffs are contractions in the square integral. -/
noncomputable section
namespace Gap.W
open MeasureTheory Critical.Spectral Metric Filter

variable {δ e : ℝ} {M : Mat ℝ}

lemma theta_cont : Continuous θ := by
  unfold θ
  fun_prop

lemma theta_nonneg (x : ℝ) : 0 ≤ θ x := le_max_left _ _

lemma theta_le (x : ℝ) : θ x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

lemma theta_off {x : ℝ} (hx : 3 ≤ |x|) : θ x = 0 := by
  exact max_eq_left ((min_le_right _ _).trans (by linarith))

lemma theta_one {x : ℝ} (hx : |x| ≤ 5/2) : θ x = 1 := by
  rw [θ, min_eq_left (by linarith), max_eq_right zero_le_one]

lemma theta_supp : HasCompactSupport θ := by
  apply HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) 3)
  intro x hx
  rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at hx
  exact theta_off (not_le.mp hx).le

lemma den_close (h : M.Near δ) (hδ : δ ≤ 1/16) {x : ℝ} (hx : |x| ≤ 3) :
    dist (M.den x) 1 ≤ 1/4 := by
  have hc : |M.c| ≤ 1/16 := h.2.2.1.trans hδ
  have hd : |M.d-1| ≤ 1/16 := h.2.2.2.trans hδ
  rw [Real.dist_eq, Mat.den, add_sub_assoc]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  linarith only [hd, mul_le_mul hc hx (abs_nonneg x) (by norm_num)]

lemma safe_eq (h : M.Near δ) (hδ : δ ≤ 1/16) {x : ℝ} (hx : |x| ≤ 3) :
    safeDen (M.den x) = M.den x :=
  safeDen_eq (den_close h hδ hx)

lemma den_pos (h : M.Near δ) (hδ : δ ≤ 1/16) {x : ℝ} (hx : |x| ≤ 3) :
    0 < M.den x := (safeDen_pos _).trans_eq (safe_eq h hδ hx)

lemma raw_eq (h : M.Near δ) (hδ : δ ≤ 1/16) {x : ℝ} (hx : |x| ≤ 3) :
    raw M x = M.mob x := by
  rw [raw, safe_eq h hδ hx, Mat.mob]

lemma den_cont (M : Mat ℝ) : Continuous M.den :=
  (continuous_const.mul continuous_id).add continuous_const

lemma raw_cont (M : Mat ℝ) : Continuous (raw M) :=
  ((continuous_const.mul continuous_id).add continuous_const).div
    (safeDen_smooth.continuous.comp (den_cont M)) fun _ => (safeDen_pos _).ne'

lemma wt_cont (M : Mat ℝ) : Continuous (wt M) :=
  (theta_cont.mul (((safeDen_smooth.continuous.comp (den_cont M)).abs).inv₀
    (fun _ => abs_ne_zero.mpr (safeDen_pos _).ne'))).mul (theta_cont.comp (raw_cont M))

lemma wt_off (M : Mat ℝ) {x : ℝ} (hx : 3 ≤ |x|) : wt M x = 0 := by
  simp [wt, theta_off hx]

lemma wt_nonneg (M : Mat ℝ) (x : ℝ) : 0 ≤ wt M x :=
  mul_nonneg (mul_nonneg (theta_nonneg _) (inv_nonneg.mpr (abs_nonneg _))) (theta_nonneg _)

lemma wt_le (h : M.Near δ) (hδ : δ ≤ 1/16) (x : ℝ) : wt M x ≤ 2 := by
  rcases le_total |x| 3 with hx | hx
  · have hl := den_close h hδ hx
    rw [Real.dist_eq] at hl
    have hd : 0 < M.den x := den_pos h hδ hx
    have hu : (M.den x)⁻¹ ≤ 2 := by
      rw [inv_eq_one_div, div_le_iff₀ hd]
      linarith [(abs_le.mp hl).1]
    rw [wt, safe_eq h hδ hx, abs_of_pos hd]
    exact (mul_le_of_le_one_right (mul_nonneg (theta_nonneg _) (inv_nonneg.mpr hd.le))
      (theta_le _)).trans ((mul_le_of_le_one_left (inv_nonneg.mpr hd.le) (theta_le _)).trans hu)
  · rw [wt_off M hx]
    norm_num

variable (S : ScalarData δ e)

lemma cf_cont (i : S.I) : Continuous (cf S i) :=
  continuous_const.mul (wt_cont (S.A i))

lemma cf_off (i : S.I) {x : ℝ} (hx : 3 ≤ |x|) : cf S i x = 0 := by
  simp [cf, wt_off _ hx]

lemma cf_nonneg (i : S.I) (x : ℝ) : 0 ≤ cf S i x :=
  mul_nonneg (by positivity) (wt_nonneg _ _)

lemma cf_le (hδ : δ ≤ 1/16) (i : S.I) (x : ℝ) :
    cf S i x ≤ (Fintype.card S.I : ℝ)⁻¹ * 2 :=
  mul_le_mul_of_nonneg_left (wt_le (S.near i) hδ x) (by positivity)

lemma v_meas (l : S.J) : Measurable (v S l) :=
  theta_cont.measurable.mul (S.meas l)

lemma v_bound (l : S.J) : ∃ C : ℝ, ∀ x, |v S l x| ≤ C := by
  obtain ⟨C,hC⟩ := S.bound l
  refine ⟨C, fun x => ?_⟩
  rw [v, abs_mul, abs_of_nonneg (theta_nonneg x)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (theta_le x)).trans (hC x)

lemma v_off (l : S.J) {x : ℝ} (hx : 3 ≤ |x|) : v S l x = 0 := by
  simp [v, theta_off hx]

lemma v_int (l : S.J) : Integrable (v S l) := by
  obtain ⟨C,hC⟩ := v_bound S l
  have hs : Function.support (v S l) ⊆ closedBall (0 : ℝ) 3 := by
    intro x hx
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
    exact le_of_not_gt fun ht => hx (v_off S l ht.le)
  apply (integrableOn_iff_integrable_of_support_subset hs).mp
  apply IntegrableOn.of_bound (isCompact_closedBall _ _).measure_lt_top
    (v_meas S l).aestronglyMeasurable C
  exact Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hC x

lemma line_cont {f : ℝ → ℝ} (hf : Continuous f) : Continuous (line S f) :=
  continuous_finsetSum _ fun i _ => (cf_cont S i).mul (hf.comp (raw_cont (S.A i)))

lemma line_off (f : ℝ → ℝ) {x : ℝ} (hx : 3 ≤ |x|) : line S f x = 0 := by
  simp [line, cf_off S _ hx]

lemma line_supp (f : ℝ → ℝ) : HasCompactSupport (line S f) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) 3)
  intro x hx
  rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at hx
  exact line_off S f (not_le.mp hx).le

lemma line_localized (hδ : δ ≤ 1/16) (f : ℝ → ℝ) (x : ℝ) :
    line S f x = θ x * realAverage S.A (fun y => θ y * f y) x := by
  rcases le_total |x| 3 with hx | hx
  · unfold line realAverage avg
    rw [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [cf, wt, raw_eq (S.near i) hδ hx, safe_eq (S.near i) hδ hx]
    ring
  · rw [line_off S f hx, theta_off hx, zero_mul]

private lemma theta_sq_le (x y : ℝ) : (θ x * y)^2 ≤ y^2 := by
  rw [mul_pow]
  apply mul_le_of_le_one_left (sq_nonneg y)
  exact pow_le_one₀ (theta_nonneg x) (theta_le x)

private lemma theta_integral_le {f : ℝ → ℝ} (hf : Continuous f) (hs : HasCompactSupport f) :
    (∫ x, (θ x * f x)^2) ≤ ∫ x, f x ^ 2 := by
  have hi : Integrable (fun x => f x ^ 2) :=
    (hf.pow 2).integrable_of_hasCompactSupport (by
      simp only [sq]
      exact hs.mul_right (f' := f))
  exact integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _) hi
    (Eventually.of_forall fun x => theta_sq_le x (f x))

private lemma line_integral_le (hδ : δ ≤ 1/16) {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ x, line S f x ^ 2) ≤ ∫ x, (realAverage S.A (fun y => θ y * f y) x)^2 := by
  have hi := S.int (fun y => θ y * f y) (theta_cont.mul hf) (fun x hx => by rw [theta_off hx.le, zero_mul])
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _) hi
  refine Eventually.of_forall fun x => ?_
  dsimp only
  rw [line_localized S hδ]
  exact theta_sq_le _ _

private lemma v_integral (f : ℝ → ℝ) (l : S.J) :
    (∫ x, v S l x * f x) = ∫ x, S.u l x * (θ x * f x) := by
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by simp [v, mul_left_comm, mul_assoc]

theorem scalar_bounds (hδ : δ ≤ 1/16) : ScalarBounds S := by
  have hoff (f : ℝ → ℝ) : ∀ x, 3 < |x| → θ x * f x = 0 :=
    fun _ hx => by rw [theta_off hx.le, zero_mul]
  constructor
  · intro f hf hs
    exact (line_integral_le S hδ hf).trans
      ((S.norm _ (theta_cont.mul hf) (hoff f)).trans (theta_integral_le hf hs))
  · intro f hf hs
    simp_rw [v_integral S f]
    exact (line_integral_le S hδ hf).trans ((S.gap _ (theta_cont.mul hf) (hoff f)).trans
      (add_le_add_left (mul_le_mul_of_nonneg_left (theta_integral_le hf hs) (sq_nonneg _)) _))
  · intro f hf hs
    simp_rw [v_integral S f]
    exact (S.bessel _ (theta_cont.mul hf) (hoff f)).trans
      (mul_le_mul_of_nonneg_left (theta_integral_le hf hs) (by norm_num))

end Gap.W
