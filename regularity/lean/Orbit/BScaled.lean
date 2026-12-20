import Orbit.VPoly
import Mathlib.Tactic.Positivity

/-! Normalize a bounded operator and choose a finite iteration count
for a prescribed bound on the unnormalized image. -/
noncomputable section
namespace HTOrbit.V

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]

def scaled (B : E →L[ℝ] F) (R : ℝ) : E →L[ℝ] F := R⁻¹ • B

def budget (R : ℝ) (m : ℕ) : ℕ := ⌈(R * ((m:ℝ)+1))^2⌉₊

theorem scaled_contract {B : E →L[ℝ] F} {R : ℝ} (hR : 1 ≤ R) (hB : ‖B‖ ≤ R) :
    ‖scaled B R‖ ≤ 1 := by
  have h := zero_lt_one.trans_le hR
  rw [scaled, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h.le), inv_mul_le_one₀ h]
  exact hB

variable [CompleteSpace E] [CompleteSpace F]

theorem scaled_decay {B : E →L[ℝ] F} {R : ℝ} (hR : 1 ≤ R) (hB : ‖B‖ ≤ R)
    (m : ℕ) {v : E} (hv : ‖v‖ = 1) :
    ‖B (iterate (scaled B R) (budget R m) v)‖ ≤ ((m:ℝ)+1)⁻¹ := by
  have hr := zero_lt_one.trans_le hR
  let x := iterate (scaled B R) (budget R m) v
  have hb : (R * ((m:ℝ)+1))^2 ≤ (budget R m : ℝ) + 1 :=
    (Nat.le_ceil _).trans (le_add_of_nonneg_right zero_le_one)
  have hs : (R * ((m:ℝ)+1) * ‖scaled B R x‖)^2 ≤ 1 := by
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_right hb (sq_nonneg _)).trans ?_
    simpa only [hv, one_pow] using decay (scaled_contract hR hB) (budget R m) v
  have h := (le_abs_self _).trans ((sq_le_one_iff_abs_le_one _).mp hs)
  have he : R * ‖scaled B R x‖ = ‖B x‖ := by
    rw [scaled, smul_apply, norm_smul, Real.norm_of_nonneg
      (inv_nonneg.mpr hr.le), ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
  change ‖B x‖ ≤ _
  rw [← he, ← one_div, le_div_iff₀ (by positivity), mul_right_comm]
  exact h

theorem scaled_zero (B : E →L[ℝ] F) (R : ℝ) (k : ℕ) {v : E} (hv : B v = 0) :
    iterate (scaled B R) k v = v := by
  induction k with
  | zero => exact iterate_zero_apply _ _
  | succ k ih =>
    rw [iterate_succ_apply, ih, rest_apply]
    have hz : scaled B R v = 0 := by rw [scaled, smul_apply, hv, smul_zero]
    rw [hz, map_zero, sub_zero]

end HTOrbit.V

