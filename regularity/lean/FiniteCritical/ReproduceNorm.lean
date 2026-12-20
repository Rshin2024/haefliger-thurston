import FiniteCritical.ReproduceMoments
import Mathlib.Tactic.FieldSimp

/-!
# Estimates for the signed operators

Only positive scales occur in the norm estimates. The unnormalized
mass records separately the powers coming from the derivative and
the ambient dimension. Passing back to a ball average costs a single
volume constant and includes the zero-dimensional case.
-/

noncomputable section
namespace Critical.Reproduce

open MeasureTheory Metric
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {s : ℝ} {f g : E → E}

def mass (k : ℕ) (s : ℝ) (f : E → E) (x : E) : ℝ :=
  (s^k)⁻¹ * (s^Module.finrank ℝ E)⁻¹ * ∫ z in ball x s, ‖f z‖ ∂μ

omit [BorelSpace E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem mass_nonneg (k : ℕ) (hs : 0 < s) (f : E → E) (x : E) :
    0 ≤ mass μ k s f x :=
  mul_nonneg (by positivity) (integral_nonneg (fun _ => norm_nonneg _))

theorem half_mass (k : ℕ) (hs : 0 < s) (hf : Continuous f) (x : E) :
    mass μ k (s/2) f x ≤ 2^k * 2^Module.finrank ℝ E * mass μ k s f x := by
  have h := setIntegral_mono_set (integrable_norm_ball μ hf x s)
    (Filter.Eventually.of_forall (fun y => norm_nonneg _))
    (Filter.Eventually.of_forall (ball_subset_ball (show s/2 ≤ s by linarith)))
  unfold mass
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans (le_of_eq ?_)
  rw [div_pow,div_pow,inv_div,inv_div]
  simp only [div_eq_mul_inv]
  ring

theorem estimate_order (n k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {s : ℝ} {f : E → E}, 0 < s → Continuous f → ∀ x,
      ‖iteratedFDeriv ℝ k (op μ n s f) x‖ ≤ C * mass μ k s f x := by
  induction n with
  | zero =>
    obtain ⟨C,hC,h⟩ := base_bound μ k
    refine ⟨C,hC,?_⟩
    intro s f hs hf x
    rw [op,mass]
    exact (h hs hf x).trans_eq (by ring)
  | succ n ih =>
    obtain ⟨C,hC,h⟩ := ih
    have hr := ratio_pos n
    have hp := sub_pos.mpr (ratio_lt n)
    refine ⟨(1-ratio n)⁻¹ * (C * (2^k * 2^Module.finrank ℝ E) + ratio n * C),
      by positivity, ?_⟩
    intro s f hs hf x
    have hs' : 0 < s/2 := by positivity
    have h₁ : ContDiff ℝ k (op μ n (s/2) f) := (smooth μ n hs' hf).of_le (by simp)
    have h₂ : ContDiff ℝ k (op μ n s f) := (smooth μ n hs hf).of_le (by simp)
    have h₃ : ContDiff ℝ k (ratio n • op μ n s f) := h₂.const_smul _
    have h₄ : ContDiff ℝ k (op μ n (s/2) f - ratio n • op μ n s f) := h₁.sub h₃
    rw [op,iteratedFDeriv_const_smul_apply h₄.contDiffAt,norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hp.le),iteratedFDeriv_sub h₁ h₃,Pi.sub_apply,
      iteratedFDeriv_const_smul_apply h₂.contDiffAt]
    rw [mul_assoc (1-ratio n)⁻¹]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hp.le)
    apply (norm_sub_le _ _).trans
    rw [norm_smul, Real.norm_of_nonneg hr.le]
    have hu := (h hs' hf x).trans (mul_le_mul_of_nonneg_left (half_mass μ k hs hf x) hC)
    have hv := mul_le_mul_of_nonneg_left (h hs hf x) hr.le
    exact (add_le_add hu hv).trans_eq (by ring)

theorem normalized_mass (k : ℕ) (hs : 0 < s) (f : E → E) (x : E) (C : ℝ) :
    C * mass μ k s f x =
      C * μ.real (ball (0:E) 1) * (s^k)⁻¹ / μ.real (ball x s) *
        ∫ z in ball x s, ‖f z‖ ∂μ := by
  have hp : 0 < μ.real (ball (0:E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos μ _ zero_lt_one).ne' measure_ball_lt_top.ne
  have hv : μ.real (ball x s) = s^Module.finrank ℝ E * μ.real (ball (0:E) 1) := by
    rw [measureReal_def, Measure.addHaar_ball_of_pos μ x hs, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
    rfl
  rw [hv,mass]
  field_simp

/-- Uniform operator constant at a finite range of orders, with the
actual Haar measure of the averaging ball in the denominator. -/
theorem estimate_range (n r : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {s : ℝ} {f : E → E} {k : ℕ},
      0 < s → Continuous f → k ≤ r → ∀ x,
      ‖iteratedFDeriv ℝ k (op μ n s f) x‖ ≤
        C * (s^k)⁻¹ / μ.real (ball x s) * ∫ z in ball x s, ‖f z‖ ∂μ := by
  choose c _ h using estimate_order μ n
  obtain ⟨B,hB⟩ := ((Set.finite_Iic r).image c).exists_le
  refine ⟨max 1 (B * μ.real (ball (0:E) 1)), le_max_left _ _, ?_⟩
  intro s f k hs hf hk x
  have he := hB _ ⟨k,hk,rfl⟩
  apply ((h k hs hf x).trans (mul_le_mul_of_nonneg_right he (mass_nonneg μ k hs f x))).trans
  rw [normalized_mass μ k hs f x]
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) measureReal_nonneg)
    (integral_nonneg (fun _ => norm_nonneg _))

/-- Locality at every derivative order, including orders beyond the
degree selected for reproduction. -/
theorem local_jet (n k : ℕ) (hs : 0 < s) (hf : Continuous f) (hg : Continuous g)
    (x : E) (eq : Set.EqOn f g (ball x s)) :
    iteratedFDeriv ℝ k (op μ n s f) x = iteratedFDeriv ℝ k (op μ n s g) x := by
  obtain ⟨C,_,h⟩ := estimate_order μ n k
  have he : (∫ z in ball x s, ‖(f-g) z‖ ∂μ) = 0 := by
    refine Eq.trans (setIntegral_congr_fun measurableSet_ball
      (g := fun _ => (0:ℝ)) ?_) (integral_zero _ _)
    intro z hz
    simp [eq hz]
  have ha := h hs (hf.sub hg) x
  rw [mass,he,mul_zero,mul_zero,sub μ n s hf hg,
    iteratedFDeriv_sub ((smooth μ n hs hf).of_le (by simp))
      ((smooth μ n hs hg).of_le (by simp)),Pi.sub_apply] at ha
  exact sub_eq_zero.mp (norm_le_zero_iff.mp ha)

theorem local_value (n : ℕ) (hs : 0 < s) (hf : Continuous f) (hg : Continuous g)
    (x : E) (eq : Set.EqOn f g (ball x s)) : op μ n s f x = op μ n s g x := by
  have h := local_jet μ n 0 hs hf hg x eq
  simpa only [iteratedFDeriv_zero_apply] using
    congrArg (fun L => L (fun _ => (0:E))) h

end Critical.Reproduce
