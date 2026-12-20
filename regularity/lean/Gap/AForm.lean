import Gap.Base
import Mathlib.Algebra.QuadraticDiscriminant

/-! Positive semidefinite real forms used in the two-power argument. -/
noncomputable section
namespace Gap

structure AForm (K : H → H → ℝ) : Prop where
  comm : ∀ x y, K x y = K y x
  add : ∀ x y z, K (x+y) z = K x z + K y z
  smul : ∀ (a : ℝ) x y, K (a • x) y = a * K x y
  pos : ∀ x, 0 ≤ K x x

/-- Cauchy–Schwarz for a positive semidefinite form. The discriminant
criterion also handles vectors in its null space. -/
theorem AForm.bound {K : H → H → ℝ} (h : AForm K) (x y : H) :
    |K x y| ≤ Real.sqrt (K x x) * Real.sqrt (K y y) := by
  have hq (t : ℝ) : 0 ≤ K x x * (t*t) + (2*K x y) * t + K y y := by
    have e := h.pos (t • x + y)
    rw [h.add, h.smul, h.comm x (t • x + y), h.add, h.smul,
      h.comm y (t • x + y), h.add, h.smul, h.comm y x] at e
    linarith only [e]
  have hd := discrim_le_zero hq
  rw [discrim] at hd
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
  rw [sq_abs, mul_pow, Real.sq_sqrt (h.pos x), Real.sq_sqrt (h.pos y)]
  linarith only [hd]

end Gap
