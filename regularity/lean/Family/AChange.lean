import Family.ASignal
import Family.CDetBounds
import Mathlib.MeasureTheory.Function.Jacobian

/-! Half-densities form a right action preserving the scalar pairing. -/

noncomputable section
namespace HTFamily.A
open Filter MeasureTheory

variable {d : ℕ} [NeZero d]

theorem half_signal {a : Maps d} {Z : Weight d} (ha : uniformD a)
    (hz : signal Z) : signal (half a Z) := by
  have hj := ha.lip_det
  have hjc := hj.continuous
  obtain ⟨C, hC, jc, _⟩ := hj
  obtain ⟨cu, B, hB, ub, us⟩ := hz.comp ha
  have h : B ≤ Real.sqrt C * B :=
    le_mul_of_one_le_left (zero_le_one.trans hB) (Real.one_le_sqrt.mpr hC)
  refine ⟨fun n => (Real.continuous_sqrt.comp (hjc n)).mul (cu n),
    Real.sqrt C * B, hB.trans h, ?_, ?_⟩
  · intro n x
    change |Real.sqrt (jac (a n) x) * Z n (a n x)| ≤ _
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul (Real.sqrt_le_sqrt ((le_abs_self _).trans (jc n x)))
      (ub n x) (abs_nonneg _) (Real.sqrt_nonneg _)
  · intro n x hx
    change Real.sqrt (jac (a n) x) * Z n (a n x) = 0
    have he : Z n (a n x) = 0 := us n x (h.trans_lt hx)
    rw [he, mul_zero]

theorem scan_signal {Z : Weight d} (hz : signal Z) (k : Key d) :
    signal (scan Z k) :=
  (half_signal k.actor hz).mul_lip k.weight

theorem half_mul {a b : Maps d} (ha : uniformD a) (hb : uniformD b) (Z : Weight d) :
    half b (half a Z) = half (a*b) Z := by
  obtain ⟨_, _, ca⟩ := ha
  obtain ⟨_, _, cb⟩ := hb
  funext n x
  change Real.sqrt (jac (b n) x) * (Real.sqrt (jac (a n) (b n x)) * Z n (a n (b n x))) =
    Real.sqrt (jac (a n * b n) x) * Z n (a n (b n x))
  rw [jac_mul (ca n) (cb n), Real.sqrt_mul ((ca n).det_pos _).le, mul_assoc, mul_left_comm]

omit [NeZero d] in
theorem half_one (Z : Weight d) : half 1 Z = Z := by
  funext n x
  change Real.sqrt (fderiv ℝ (id : E d → E d) x).det * Z n x = Z n x
  rw [fderiv_id, show (ContinuousLinearMap.id ℝ (E d)).det = 1 from LinearMap.det_id,
    Real.sqrt_one, one_mul]

theorem integral_half {h : Maps d} (hh : uniformD h) (U V : Weight d) (n : ℕ) :
    (∫ x, half h U n x * half h V n x) = ∫ x, U n x * V n x := by
  obtain ⟨_, _, hc⟩ := hh
  have hd : ∀ x ∈ Set.univ,
      HasFDerivWithinAt (h n : E d → E d) (fderiv ℝ (h n : E d → E d) x) Set.univ x :=
    fun x _ => ((hc n).1.regular.differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt
  have he := integral_image_eq_integral_abs_det_fderiv_smul volume MeasurableSet.univ
    hd (h n).injective.injOn (fun x => U n x * V n x)
  rw [Set.image_univ_of_surjective (h n).surjective, setIntegral_univ, setIntegral_univ] at he
  refine Eq.trans ?_ he.symm
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  change Real.sqrt (jac (h n) x) * U n (h n x) *
    (Real.sqrt (jac (h n) x) * V n (h n x)) = |jac (h n) x| • (U n (h n x) * V n (h n x))
  rw [mul_mul_mul_comm, Real.mul_self_sqrt ((hc n).det_pos x).le,
    abs_of_pos ((hc n).det_pos x), smul_eq_mul]

theorem sdot_half {h : Maps d} (hh : uniformD h) (U V : Weight d) :
    sdot (half h U) (half h V) = sdot U V := by
  unfold sdot
  exact congrArg (limUnder uf) (funext (integral_half hh U V))

end HTFamily.A
