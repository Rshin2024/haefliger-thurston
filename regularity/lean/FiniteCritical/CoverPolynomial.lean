import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Taylor polynomials on real normed spaces. We differentiate the moving
Taylor polynomial along a segment, then integrate the single surviving term.
Finite power series identify the polynomial and its vanishing high jet.
-/

noncomputable section
namespace Critical.Cover
open Set Metric MeasureTheory
open scoped ContDiff ENNReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Taylor polynomial with all degrees strictly below r. -/
def polynomial (f : E → F) (r : ℕ) (y z : E) : F :=
  ∑ k ∈ Finset.range r, ((k.factorial : ℝ)⁻¹) •
    (iteratedFDeriv ℝ k f y (fun _ => z - y))

/-- Coefficients of the Taylor polynomial at its chosen center. -/
def coefficients (f : E → F) (r : ℕ) (y : E) : FormalMultilinearSeries ℝ E F :=
  fun k => if k < r then ((k.factorial : ℝ)⁻¹) • iteratedFDeriv ℝ k f y else 0

theorem polynomial_at_center (f : E → F) (r : ℕ) (y : E) :
    HasFiniteFPowerSeriesOnBall (polynomial f r y) (coefficients f r y) y r ⊤ := by
  apply HasFiniteFPowerSeriesOnBall.mk' _ ENNReal.zero_lt_top
  · intro z _
    unfold polynomial
    apply Finset.sum_congr rfl
    intro k hk
    simp [coefficients,Finset.mem_range.mp hk]
  · intro m hm
    simp [coefficients,not_lt.mpr hm]

/-- Its finite expansion can be moved to every center. -/
theorem polynomial_series (f : E → F) (r : ℕ) (y x : E) :
    ∃ (p : FormalMultilinearSeries ℝ E F) (R : ℝ≥0∞),
      HasFiniteFPowerSeriesOnBall (polynomial f r y) p x r R := by
  have h := polynomial_at_center f r y
  have h' := h.changeOrigin (y := x-y) ENNReal.coe_lt_top
  rw [add_sub_cancel] at h'
  exact ⟨_,_,h'⟩

theorem polynomial_smooth (f : E → F) (r : ℕ) (y : E) :
    ContDiff ℝ ∞ (polynomial f r y) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  obtain ⟨_,_,h⟩ := polynomial_series f r y x
  exact h.cpolynomialAt.contDiffAt

theorem polynomial_flat [CompleteSpace F] (f : E → F) (r : ℕ) (y x : E) :
    iteratedFDeriv ℝ r (polynomial f r y) x = 0 := by
  obtain ⟨p,R,h⟩ := polynomial_series f r y x
  ext v
  rw [h.toHasFPowerSeriesOnBall.iteratedFDeriv_eq_sum_of_completeSpace v]
  simp [h.finite r le_rfl]

/-- The coefficient of the order-k jet at parameter t. -/
def weight (k : ℕ) (t : ℝ) := (1-t)^k / k.factorial

theorem weight_derivative (k : ℕ) (t : ℝ) :
    HasDerivAt (weight (k+1)) (-weight k t) t := by
  have h := (((hasDerivAt_id' t).const_sub 1).pow (k+1)).div_const
    (((k+1).factorial : ℕ) : ℝ)
  convert! h using 1
  unfold weight
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    Nat.add_sub_cancel]
  have hp : 0 < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  field_simp

theorem weight_bound (k : ℕ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ‖weight k t‖ ≤ 1 := by
  have hp : (1:ℝ) ≤ k.factorial := by exact_mod_cast Nat.factorial_pos k
  have h : 0 ≤ 1-t := sub_nonneg.mpr ht.2
  unfold weight
  rw [Real.norm_of_nonneg (div_nonneg (pow_nonneg h k) (zero_le_one.trans hp))]
  exact div_le_one_of_le₀ ((pow_le_one₀ h (sub_le_self _ ht.1)).trans hp)
    (zero_le_one.trans hp)


/-- Directional jets evaluated repeatedly on the segment vector. -/
def along (f : E → F) (y z : E) (k : ℕ) (t : ℝ) :=
  iteratedFDeriv ℝ k f (y + t • (z-y)) (fun _ => z-y)

theorem along_derivative {r k : ℕ} {f : E → F} (hf : ContDiff ℝ r f)
    (hk : k < r) (y z : E) (t : ℝ) :
    HasDerivAt (along f y z k) (along f y z (k+1) t) t := by
  have hd := hf.differentiable_iteratedFDeriv (m := k) (by exact_mod_cast hk)
  have hline : HasDerivAt (fun s : ℝ => y + s • (z-y)) (z-y) t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (z-y)).const_add y
  have h := ((hd (y+t • (z-y))).hasFDerivAt.continuousMultilinear_apply_const
    (fun _ => z-y)).comp_hasDerivAt t hline
  exact h

theorem along_continuous {r : ℕ} {f : E → F} (hf : ContDiff ℝ r f)
    (y z : E) : Continuous (along f y z r) := by
  let C := ContinuousMultilinearMap.apply ℝ (fun _ : Fin r => E) F (fun _ => z-y)
  have hline : Continuous (fun s : ℝ => y + s • (z-y)) :=
    continuous_const.add (continuous_id.smul continuous_const)
  exact C.continuous.comp (hf.continuous_iteratedFDeriv'.comp hline)

private def moving (A : ℕ → ℝ → F) (n : ℕ) (t : ℝ) :=
  ∑ k ∈ Finset.range (n+1), weight k t • A k t

private theorem moving_derivative (A : ℕ → ℝ → F) (n : ℕ)
    (hA : ∀ k ≤ n, ∀ t, HasDerivAt (A k) (A (k+1) t) t) (t : ℝ) :
    HasDerivAt (moving A n) (weight n t • A (n+1) t) t := by
  induction n with
  | zero =>
    have h : moving A 0 = A 0 := by
      funext a
      simp [moving, weight]
    rw [h]
    simpa [weight] using hA 0 le_rfl t
  | succ n ih =>
    have h := (ih (fun k hk => hA k (Nat.le_succ_of_le hk))).fun_add
      ((weight_derivative n t).smul (hA (n+1) le_rfl t))
    have he : moving A (n+1) =
        fun s => moving A n s + weight (n+1) s • A (n+1) s := by
      funext s
      exact Finset.sum_range_succ _ _
    rw [he]
    rw [neg_smul, ← sub_eq_add_neg, add_sub_cancel] at h
    exact h

private theorem moving_one (A : ℕ → ℝ → F) (n : ℕ) :
    moving A n 1 = A 0 1 := by
  unfold moving
  rw [Finset.sum_eq_single_of_mem 0 (by simp)]
  · simp [weight]
  · intro k _ hk
    simp [weight,zero_pow hk]

private theorem moving_zero (f : E → F) (n : ℕ) (y z : E) :
    moving (along f y z) n 0 = polynomial f (n+1) y z := by
  simp [moving,along,weight,polynomial]


/-- The exact integral Taylor remainder along a segment. -/
theorem polynomial_remainder [CompleteSpace F] {n : ℕ} {f : E → F}
    (hf : ContDiff ℝ (n+1 : ℕ) f) (y z : E) :
    f z - polynomial f (n+1) y z =
      ∫ t in (0 : ℝ)..1, weight n t • along f y z (n+1) t := by
  have hder := moving_derivative (along f y z) n
    (fun k hk => along_derivative hf (Nat.lt_succ_of_le hk) y z)
  have hw : Continuous (weight n) := by unfold weight; fun_prop
  have hc := hw.smul (along_continuous hf y z)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hder t) (hc.intervalIntegrable _ _), moving_one, moving_zero]
  simp [along]

/-- Upper bound with the diagonal vector norm raised to order r. -/
theorem polynomial_remainder_le [CompleteSpace F] {r : ℕ} (hr : 0 < r)
    {f : E → F} (hf : ContDiff ℝ r f) (y z : E) :
    ‖f z - polynomial f r y z‖ ≤ ‖z-y‖^r *
      ∫ t in Ioc (0:ℝ) 1, ‖iteratedFDeriv ℝ r f (y + t • (z-y))‖ := by
  cases r with
  | zero => exact (Nat.lt_irrefl _ hr).elim
  | succ n =>
    have hw : Continuous (weight n) := by unfold weight; fun_prop
    have hc := hw.smul (along_continuous hf y z)
    have hg : Continuous (fun t : ℝ =>
        ‖z-y‖^(n+1) * ‖iteratedFDeriv ℝ (n+1) f (y + t • (z-y))‖) :=
      continuous_const.mul (hf.continuous_iteratedFDeriv'.comp
        (continuous_const.add (continuous_id.smul continuous_const))).norm
    rw [polynomial_remainder hf y z,
      ← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_const_mul]
    refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans
      (intervalIntegral.integral_mono_on zero_le_one (hc.norm.intervalIntegrable _ _)
        (hg.intervalIntegrable _ _) ?_)
    intro t ht
    rw [norm_smul]
    refine le_trans (mul_le_of_le_one_left (norm_nonneg _) (weight_bound n ht)) ?_
    have bound := (iteratedFDeriv ℝ (n+1) f (y + t • (z-y))).le_opNorm (fun _ => z-y)
    simpa only [along, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      mul_comm] using bound

end Critical.Cover
