import Gap.MMatrix
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! The scalar derivative and half-density for a determinant-one Möbius map. -/
namespace Gap
open Critical.Spectral

theorem mob_deriv {A : Mat ℝ} (ha : A.det = 1) {x : ℝ} (hx : A.den x ≠ 0) :
    HasDerivAt A.mob ((A.den x ^ 2)⁻¹) x := by
  have line (a b : ℝ) : HasDerivAt (fun t : ℝ => a*t + b) a x := by
    simpa only [mul_one] using ((hasDerivAt_id' x).const_mul a).add_const b
  have hd : HasDerivAt A.den A.c x := line A.c A.d
  have h := (line A.a A.b).fun_div hd hx
  have num : A.a * A.den x - (A.a*x + A.b) * A.c = 1 := by
    rw [← ha]
    unfold Mat.den Mat.det
    ring
  rw [num, one_div] at h
  exact h

theorem homMat_halfJac {A : Mat ℝ} (ha : A.det = 1) {x : ℝ} (hx : A.den x ≠ 0) :
    MatGroup.halfJac (homMat A ha) x = |A.den x|⁻¹ := by
  rw [MatGroup.halfJac, homMat_act ha]
  change Real.sqrt |(fderiv ℝ A.mob x).toLinearMap.det| = _
  rw [LinearMap.det_ring]
  change Real.sqrt |deriv A.mob x| = _
  rw [(mob_deriv ha hx).deriv, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _)),
    Real.sqrt_inv, Real.sqrt_sq_eq_abs]

end Gap
