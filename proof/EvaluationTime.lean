import EvaluationLog
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Finite Taylor estimates for repeated pullback differentiation

If every derivative in a tower is -z times the next entry, the nth remainder
is bounded by |z|^n times the sup bound of just the nth entry. The proof is
an induction by the ordinary mean value inequality, with no infinite series.
-/
noncomputable section
namespace HaefligerThurston.Evaluation
open Set

theorem coef_succ (k : ℕ) : ((k:ℝ)+1) * coef (k+1) = -(coef k : ℝ) := by
  simp [coef, Nat.factorial_succ, pow_succ]
  field_simp

def approx (z : ℝ) (v : ℕ → ℝ) (n : ℕ) (s : ℝ) :=
  ∑ k ∈ Finset.range n, (s*z)^k * (coef k * v k)

lemma approx_deriv (z : ℝ) (v : ℕ → ℝ) (n : ℕ) (s : ℝ) :
    HasDerivAt (approx z v (n+1)) (-z * approx z (fun i => v (i+1)) n s) s := by
  have e : approx z v (n+1) = fun u =>
      (∑ k ∈ Finset.range n, (u*z)^(k+1) * (coef (k+1) * v (k+1))) + v 0 := by
    funext u
    rw [approx, Finset.sum_range_succ']
    simp
  rw [e, approx, Finset.mul_sum]
  apply HasDerivAt.add_const
  refine HasDerivAt.fun_sum (A:=fun k u => (u*z)^(k+1) * (coef (k+1) * v (k+1))) ?_
  intro k _
  have hd := (((hasDerivAt_id' s).mul_const z).fun_pow (k+1)).mul_const
    ((coef (k+1) : ℝ) * v (k+1))
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, one_mul] at hd
  apply hd.congr_deriv
  linear_combination (s*z)^k * z * v (k+1) * (coef_succ k)

lemma approx_start (z : ℝ) (v : ℕ → ℝ) (n : ℕ) : approx z v (n+1) 0 = v 0 := by
  rw [approx, Finset.sum_range_succ']
  simp

lemma unit_mvt {f d : ℝ → ℝ} {B : ℝ} (hd : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt f (d s) s)
    (hb : ∀ s ∈ Icc (0:ℝ) 1, |d s| ≤ B) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    |f s - f 0| ≤ B := by
  have h₀ : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hB := (abs_nonneg _).trans (hb 0 h₀)
  have e := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx => (hd x hx).hasDerivWithinAt)
    (fun x hx => by rw [Real.norm_eq_abs]; exact hb x hx) h₀ hs
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg hs.1] at e
  exact e.trans (mul_le_of_le_one_right hB hs.2)

/-- Error bound for a derivative tower. Only times in the unit interval occur. -/
theorem time_remainder {z B : ℝ} (g : ℕ → ℝ → ℝ)
    (hd : ∀ k s, s ∈ Icc (0:ℝ) 1 → HasDerivAt (g k) (-z * g (k+1) s) s)
    (n : ℕ) (hb : ∀ s ∈ Icc (0:ℝ) 1, |g n s| ≤ B) :
    ∀ s ∈ Icc (0:ℝ) 1, |g 0 s - approx z (fun k => g k 0) n s| ≤ |z|^n * B := by
  induction n generalizing g with
  | zero =>
    intro s hs
    simpa [approx] using hb s hs
  | succ n ih =>
    intro s hs
    have he := ih (fun k => g (k+1)) (fun k u hu => hd (k+1) u hu) hb
    let f := fun u => g 0 u - approx z (fun k => g k 0) (n+1) u
    let d := fun u => -z * g 1 u - -z * approx z (fun k => g (k+1) 0) n u
    have hf (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : HasDerivAt f (d u) u :=
      (hd 0 u hu).sub (approx_deriv z _ n u)
    have hd' (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : |d u| ≤ |z|^(n+1)*B := by
      rw [show d u = -z * (g 1 u - approx z (fun k => g (k+1) 0) n u) from (mul_sub ..).symm,
        abs_mul, abs_neg, pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left (he u hu) (abs_nonneg _)
    have e := unit_mvt hf hd' hs
    have ef : f 0 = 0 := by simp [f,approx_start]
    rw [ef, sub_zero] at e
    exact e
end HaefligerThurston.Evaluation
