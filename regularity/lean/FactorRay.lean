import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A one-dimensional estimate for compactly supported jets

The endpoint term uses (1+t)‖f(t)‖². The weighted steps use
t^(2m+1)‖f(t)‖² and integration of its derivative. This will give a
direct high-order Sobolev estimate by averaging rays in the ambient space.
-/

noncomputable section
namespace HaefligerThurston.Factor.Ray
open MeasureTheory Set
open scoped RealInnerProductSpace

variable {V W : Type*} [NormedAddCommGroup V] [NormedAddCommGroup W]

def energy (m : ℕ) (f : ℝ → V) : ℝ :=
  ∫ t in (0:ℝ)..1, t^(2*m) * ‖f t‖^2

lemma energy_mono {f : ℝ → V} {g : ℝ → W} {K : ℝ} (m : ℕ)
    (hf : Continuous f) (hg : Continuous g)
    (h : ∀ t, ‖f t‖ ≤ K*‖g t‖) : energy m f ≤ K^2 * energy m g := by
  unfold energy
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on zero_le_one
    (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)
  intro t ht
  have hh := pow_le_pow_left₀ (norm_nonneg _) (h t) 2
  rw [mul_pow] at hh
  rw [mul_left_comm (K^2)]
  exact mul_le_mul_of_nonneg_left hh (pow_nonneg ht.1 _)

variable [InnerProductSpace ℝ V] {f f' : ℝ → V}

lemma initial (hf : ∀ t, HasDerivAt f (f' t) t) (hc : Continuous f') (hz : f 1 = 0) :
    ‖f 0‖^2 ≤ 4 * energy 0 f' := by
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  let d := fun t => ‖f t‖^2 + (1+t) * (2 * ⟪f t, f' t⟫)
  have hd : Continuous d := by unfold d; fun_prop
  have hp : ∀ t, HasDerivAt (fun s => (1+s)*‖f s‖^2) (d t) t := by
    intro t
    simpa only [d, id_eq, one_mul, Pi.mul_def] using
      (((hasDerivAt_id t).const_add 1).mul (hf t).norm_sq)
  have hb : ∀ t ∈ Icc (0:ℝ) 1, (-4)*‖f' t‖^2 ≤ d t := by
    intro t ht
    have hl := (abs_le.mp (abs_real_inner_le_norm (f t) (f' t))).1
    have h1 := mul_le_mul_of_nonneg_left hl (show 0 ≤ 1+t by linarith [ht.1])
    have h2 := mul_le_mul_of_nonneg_right ht.2
      (mul_nonneg (norm_nonneg (f t)) (norm_nonneg (f' t)))
    unfold d
    nlinarith only [h1, h2, sq_nonneg (‖f t‖ - 2*‖f' t‖)]
  have he := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    (Continuous.intervalIntegrable (by fun_prop) _ _) (hd.intervalIntegrable _ _) hb
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hp t) (hd.intervalIntegrable _ _),
    hz, norm_zero] at he
  simp only [energy, mul_zero, pow_zero, one_mul]
  linarith

lemma weighted (m : ℕ) (hf : ∀ t, HasDerivAt f (f' t) t) (hc : Continuous f')
    (hz : f 1 = 0) : energy m f ≤ 4 * energy (m+1) f' := by
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  let d := fun t => (↑(2*m+1) : ℝ) * t^(2*m) * ‖f t‖^2 +
    t^(2*m+1) * (2 * ⟪f t, f' t⟫)
  have hd : Continuous d := by unfold d; fun_prop
  have hp : ∀ t, HasDerivAt (fun s => s^(2*m+1)*‖f s‖^2) (d t) t := by
    intro t
    exact (hasDerivAt_pow (2*m+1) t).mul (hf t).norm_sq
  have hb : ∀ t ∈ Icc (0:ℝ) 1,
      t^(2*m) * ‖f t‖^2 - 4 * (t^(2*(m+1)) * ‖f' t‖^2) ≤ 2*d t := by
    intro t ht
    have hl := (abs_le.mp (abs_real_inner_le_norm (f t) (f' t))).1
    have h1 := mul_le_mul_of_nonneg_left hl ht.1
    have h2 := mul_le_mul_of_nonneg_left
      (show (1:ℝ) ≤ ↑(2*m+1) by exact_mod_cast (show 1 ≤ 2*m+1 by omega))
      (sq_nonneg ‖f t‖)
    have h3 : ‖f t‖^2 - 4*t^2*‖f' t‖^2 ≤
        2 * ((↑(2*m+1) : ℝ)*‖f t‖^2 + t*(2*⟪f t,f' t⟫)) := by
      nlinarith only [h1, h2, sq_nonneg (‖f t‖ - 2*t*‖f' t‖)]
    unfold d
    rw [show 2*(m+1) = 2*m+2 by omega, pow_add t (2*m) 2, pow_succ t (2*m)]
    linarith only [mul_le_mul_of_nonneg_left h3 (pow_nonneg ht.1 (2*m))]
  have he := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _) hb
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hp t) (hd.intervalIntegrable _ _),
    hz, norm_zero, zero_pow (by omega : 2*m+1 ≠ 0)] at he
  unfold energy
  linarith

end HaefligerThurston.Factor.Ray
