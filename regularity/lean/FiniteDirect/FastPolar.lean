import FiniteDirect.Order
import FiniteDirect.GermFiber
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Convert an angle and a bounded coordinate to a pair of bounded
coordinates. Radius at least one ensures that no derivative shrinks. -/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteOrderTools.FiniteGerms.Fast
open scoped ContDiff

variable {n : ℕ}

/-- Use coordinate `a` as the angle and `b` as a radial displacement. -/
def polar (a b : Fin n) (R : ℝ) (x : Model n) : Model n :=
  WithLp.toLp 2 fun j =>
    if j = a then (R + x b) * Real.sin (x a)
    else if j = b then (R + x b) * Real.cos (x a) else x j

omit [FiniteDirect.Regularity] in
lemma polar_apply (a b : Fin n) (R : ℝ) (x : Model n) (j : Fin n) :
    polar a b R x j =
      if j = a then (R + x b) * Real.sin (x a)
      else if j = b then (R + x b) * Real.cos (x a) else x j := rfl

lemma polar_smooth (a b : Fin n) (R : ℝ) : ContDiff ℝ FiniteDirect.order (polar a b R) := by
  have h (i : Fin n) : ContDiff ℝ FiniteDirect.order (fun x : Model n => x i) := contDiff_piLp_apply 2
  apply (contDiff_piLp 2).mpr
  intro j
  simp only [polar_apply]
  by_cases ha : j = a
  · simp only [ha, ite_true]
    exact (contDiff_const.add (h b)).mul (h a).sin
  simp only [ite_eq_right ha]
  by_cases hb : j = b
  · simp only [ite_eq_left hb]
    exact (contDiff_const.add (h b)).mul (h a).cos
  simp only [ite_eq_right hb]
  exact h j

lemma polar_deriv (a b : Fin n) (R : ℝ) (x v : Model n) (j : Fin n) :
    fderiv ℝ (polar a b R) x v j =
    if j = a then
      (R + x b) * (Real.cos (x a) * v a) + Real.sin (x a) * v b
    else if j = b then
      (R + x b) * (-Real.sin (x a) * v a) + Real.cos (x a) * v b
    else v j := by
  have ha := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x a
  have hb := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x b
  have hj := (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (polar a b R x) j).comp x
    (((polar_smooth a b R).differentiable (by simp)) x).hasFDerivAt
  simp only [Function.comp_def, polar_apply] at hj
  by_cases h : j = a
  · simp only [ite_eq_left h] at hj ⊢
    exact DFunLike.congr_fun (hj.unique ((hb.const_add R).mul ha.sin)) v
  simp only [ite_eq_right h] at hj ⊢
  by_cases k : j = b
  · simp only [ite_eq_left k] at hj ⊢
    exact DFunLike.congr_fun (hj.unique ((hb.const_add R).mul ha.cos)) v
  simp only [ite_eq_right k] at hj ⊢
  exact DFunLike.congr_fun (hj.unique (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x j)) v

omit [FiniteDirect.Regularity] in
private lemma pair_bound {r t x y : ℝ} (h : 1 ≤ r) :
    x^2 + y^2 ≤ (r * (Real.cos t * x) + Real.sin t * y)^2 +
      (r * (-Real.sin t * x) + Real.cos t * y)^2 := by
  calc
    _ ≤ (r*x)^2 + y^2 := add_le_add_left (by
      rw [mul_pow]
      exact le_mul_of_one_le_left (sq_nonneg x) (by nlinarith)) _
    _ = (Real.sin t ^ 2 + Real.cos t ^ 2) * ((r*x)^2 + y^2) := by
      rw [Real.sin_sq_add_cos_sq, one_mul]
    _ = _ := by ring

omit [FiniteDirect.Regularity] in
private lemma norm_split (v : Model n) {a b : Fin n} (h : a ≠ b) :
    ‖v‖ ^ 2 = (v a ^ 2 + v b ^ 2) +
      ∑ j ∈ (Finset.univ.erase a).erase b, v j ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ a),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h.symm, Finset.mem_univ b⟩), add_assoc]

lemma polar_expands {a b : Fin n} (hne : a ≠ b) {R : ℝ} {x : Model n}
    (h : 1 ≤ R + x b) (v : Model n) : ‖v‖ ≤ ‖fderiv ℝ (polar a b R) x v‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_split _ hne, norm_split _ hne]
  apply add_le_add
  · simp only [polar_deriv, ite_true, ite_eq_right hne.symm]
    exact pair_bound h
  apply Finset.sum_le_sum
  intro j hj
  obtain ⟨hb,hj'⟩ := Finset.mem_erase.mp hj
  have ha := (Finset.mem_erase.mp hj').1
  simp only [polar_deriv, ite_eq_right ha, ite_eq_right hb, le_refl]

end FiniteOrderTools.FiniteGerms.Fast
