import Family.FBase
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! Iterated derivatives of scalar plane waves, with their phase shift removed. -/
noncomputable section
namespace HTFamily.F
open scoped ContDiff

variable {d : ℕ} [NeZero d]
omit [NeZero d]

theorem oscill_contDiff (θ : E d) (ρ p : ℝ) :
    ContDiff ℝ ∞ (oscill θ ρ p) :=
  ((contDiff_const.mul (innerSL ℝ θ).contDiff).add contDiff_const).cos

private theorem oscill_step (θ : E d) (ρ p : ℝ) (x : E d) :
    HasFDerivAt (oscill θ ρ (p - Real.pi / 2))
      ((oscill θ ρ p x * ρ) • innerSL ℝ θ) x := by
  have hl : HasFDerivAt (fun y : E d => ρ * inner ℝ θ y + (p - Real.pi / 2))
      (ρ • innerSL ℝ θ) x :=
    ((innerSL ℝ θ).hasFDerivAt.const_mul ρ).add_const _
  have h := hl.cos
  rw [← add_sub_assoc, Real.sin_sub_pi_div_two, neg_neg, smul_smul] at h
  exact h

theorem oscill_iteratedFDeriv (m : ℕ) (θ : E d) (ρ p : ℝ)
    (x : E d) (h : Fin m → E d) :
    iteratedFDeriv ℝ m (oscill θ ρ (phase m p)) x h =
      ρ^m * oscill θ ρ p x * ∏ i, inner ℝ θ (h i) := by
  induction m generalizing p x with
  | zero => simp [phase]
  | succ m ih =>
    have hs : phase (m+1) p = phase m (p - Real.pi / 2) := by
      simp only [phase, Nat.cast_add, Nat.cast_one]
      ring
    rw [hs]
    have hd := (oscill_contDiff θ ρ (phase m (p - Real.pi / 2))).differentiable_iteratedFDeriv
      (m := m) (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top m)) x
    rw [hd.iteratedFDeriv_succ_apply_left']
    simp_rw [ih]
    have hstep := ((oscill_step θ ρ p x).const_mul (ρ^m)).mul_const
      (∏ i, inner ℝ θ (Fin.tail h i))
    rw [hstep.fderiv, Fin.prod_univ_succ]
    simp [Fin.tail, innerSL_apply_apply, pow_succ]
    ring

theorem norm_oscill_iteratedFDeriv_le (m : ℕ) {θ : E d} {ρ : ℝ}
    (hθ : ‖θ‖ = 1) (hρ : 0 ≤ ρ) (p : ℝ) (x : E d) :
    ‖iteratedFDeriv ℝ m (oscill θ ρ p) x‖ ≤ ρ^m := by
  apply ContinuousMultilinearMap.opNorm_le_bound (pow_nonneg hρ m)
  intro h
  let q := p + (m : ℝ) * (Real.pi / 2)
  have hp : phase m q = p := by simp [phase, q]
  have he := oscill_iteratedFDeriv m θ ρ q x h
  rw [hp] at he
  rw [he, norm_mul, norm_mul, norm_pow, Real.norm_of_nonneg hρ, norm_prod]
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · exact mul_le_of_le_one_right (pow_nonneg hρ m)
      (by simpa only [oscill, Real.norm_eq_abs] using
        Real.abs_cos_le_one (ρ * inner ℝ θ x + q))
  · exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => by
      simpa only [hθ, one_mul] using norm_inner_le_norm (𝕜 := ℝ) θ (h i)

end HTFamily.F
