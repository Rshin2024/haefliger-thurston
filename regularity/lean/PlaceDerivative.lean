import PlaceCoordinate

/-!
# Polynomial derivatives on the reciprocal axis

The positive and negative motions are estimated only at the paired
source and target points of a valid slot. The inverse denominator at
the target is the reciprocal of the forward denominator.
-/

noncomputable section
namespace HaefligerThurston.Placement
open Rapid Shifts Set Filter
open scoped ContDiff Pointwise

variable {s x M : ℝ}

lemma travel_smooth (h : 0 < 1+s*(1-x)) : ContDiffAt ℝ ∞ (travel s) x :=
  contDiffAt_const.sub ((rat_smooth h).comp x (contDiffAt_const.sub contDiffAt_id))

lemma reflected (f : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    ‖iteratedFDeriv ℝ n (fun z => f (1-z)) x‖ = ‖iteratedFDeriv ℝ n f (1-x)‖ := by
  rw [← iteratedFDerivWithin_univ,iteratedFDerivWithin_comp_const_sub]
  simp [norm_smul,iteratedFDerivWithin_univ]

lemma travel_derivative (h : 0 < 1+s*(1-x)) (k : ℕ) :
    ‖iteratedFDeriv ℝ (k+1) (travel s) x‖ =
      ((k+1).factorial:ℝ) * |s|^k * ((1+s*(1-x))⁻¹)^(k+2) := by
  have e : ContDiffAt ℝ ∞ (fun z => rat s (1-z)) x :=
    (rat_smooth h).comp x (contDiffAt_const.sub contDiffAt_id)
  change ‖iteratedFDeriv ℝ (k+1) ((fun _ => (1:ℝ)) - (fun z => rat s (1-z))) x‖ = _
  rw [iteratedFDeriv_sub_apply contDiffAt_const (e.of_le (by simp)),
    iteratedFDeriv_const_of_ne (Nat.succ_ne_zero _),Pi.zero_apply,zero_sub,norm_neg,reflected,rat_order k h]

lemma travel_bound (h : 0 < 1+s*(1-x)) (hs : |s| ≤ M) (hd : (1+s*(1-x))⁻¹ ≤ M)
    (k : ℕ) :
    ‖iteratedFDeriv ℝ (k+1) (travel s) x‖ ≤ ((k+1).factorial:ℝ) * M^(2*(k+1)) := by
  rw [travel_derivative h,show 2*(k+1) = k+(k+2) by omega,pow_add M k (k+2),← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hs k)
    (Nat.cast_nonneg _)) (pow_le_pow_left₀ (inv_pos.mpr h).le hd _) (by positivity)
    (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ((abs_nonneg _).trans hs) _))

def size (s : ℝ) := 1+2*s

lemma size_one (hs : 0 ≤ s) : 1 ≤ size s := by rw [size];linarith

lemma paired_derivatives (hs : 0 ≤ s) (hx : |x| < 1) (k : ℕ) :
    ‖iteratedFDeriv ℝ (k+1) (travel s) x‖ ≤ ((k+1).factorial:ℝ) * size s^(2*(k+1)) ∧
    ‖iteratedFDeriv ℝ (k+1) (travel (-s)) (travel s x)‖ ≤
      ((k+1).factorial:ℝ) * size s^(2*(k+1)) := by
  have he := travel_denom (abs_lt.mp hx).2 hs
  have hp := zero_lt_one.trans_le he
  have hm : |s| ≤ size s := by rw [abs_of_nonneg hs,size]; linarith
  refine ⟨travel_bound hp hm ((inv_le_one_of_one_le₀ he).trans (size_one hs)) k,?_⟩
  apply travel_bound _ (by rwa [abs_neg]) _ k
  · rw [travel_back_denom (abs_lt.mp hx).2 hs]
    exact inv_pos.mpr hp
  · rw [travel_back_denom (abs_lt.mp hx).2 hs,inv_inv,size]
    linarith [mul_le_mul_of_nonneg_left (show 1-x ≤ 2 by linarith [(abs_lt.mp hx).1]) hs]

end HaefligerThurston.Placement
