import Orbit.FOscill
import Orbit.FProduct

/-! The highest derivative of a cell displacement and the cutoff error. -/
noncomputable section
namespace HTOrbit.F
open scoped ContDiff

variable {d : Shape} {a B L ρ p : ℝ} {b : Scalar d} {θ x : E d}

theorem atom_error (ha : 0 ≤ a) (hb : ContDiff ℝ ∞ b) (hθ : ‖θ‖ = 1)
    (hB : 1 ≤ B) (hL : 1 ≤ L) (hρ : L ≤ ρ)
    (hb' : ∀ j ≤ d.d+1, ‖iteratedFDeriv ℝ j b x‖ ≤ B * L^j) (l : Ind d) :
    |iteratedFDeriv ℝ (d.d+1) (atom a b θ ρ p) x (Fin.snoc (fun j => basis (l j)) θ) -
      a * b x * oscill θ ρ p x * power θ l| ≤ (2:ℝ)^(d.d+1) * B * a * (L / ρ) := by
  have hr : 0 < ρ := lt_of_lt_of_le zero_lt_one (hL.trans hρ)
  let h : Fin (d.d+1) → E d := Fin.snoc (fun j => basis (l j)) θ
  let w := oscill θ ρ (phase (d.d+1) p)
  let f : Scalar d := fun y => b y * w y
  have hw : ContDiff ℝ ∞ w := oscill_contDiff _ _ _
  have hf : ContDiff ℝ (d.d+1 : ℕ) f := (hb.mul hw).of_le (by simp)
  have hprod : (∏ i, inner ℝ θ (h i)) = power θ l := by
    rw [Fin.prod_univ_castSucc]
    simp [h, Fin.snoc_castSucc, basis, EuclideanSpace.inner_single_right, hθ, power]
  have hjet : iteratedFDeriv ℝ (d.d+1) w x h = ρ^(d.d+1) * oscill θ ρ p x * power θ l := by
    rw [← hprod]
    exact oscill_iteratedFDeriv (d.d+1) θ ρ p x h
  let R := iteratedFDeriv ℝ (d.d+1) f x - (b x) • iteratedFDeriv ℝ (d.d+1) w x
  have hrm : ‖R‖ ≤ (2:ℝ)^(d.d+1) * B * L * ρ^d.d := by
    exact product_remainder hb hw hB hL hρ hb'
      (fun j _ => norm_oscill_iteratedFDeriv_le j hθ hr.le _ _) (by omega)
  have he : |R h| ≤ (2:ℝ)^(d.d+1) * B * L * ρ^d.d := by
    rw [← Real.norm_eq_abs]
    apply (R.le_opNorm h).trans
    rw [Fin.prod_univ_castSucc]
    simpa [h, Fin.snoc_castSucc, basis, EuclideanSpace.single, hθ] using hrm
  let c := a / ρ^(d.d+1)
  have hc : 0 ≤ c := div_nonneg ha (by positivity)
  have hcρ : c * ρ^(d.d+1) = a := div_mul_cancel₀ _ (pow_ne_zero _ hr.ne')
  have hmain : c * (b x * iteratedFDeriv ℝ (d.d+1) w x h) =
      a * b x * oscill θ ρ p x * power θ l := by
    rw [hjet, ← hcρ]
    ring
  have hscale : atom a b θ ρ p = c • f := rfl
  rw [hscale, iteratedFDeriv_const_smul_apply hf.contDiffAt, ← hmain]
  change |c * iteratedFDeriv ℝ (d.d+1) f x h - c * (b x * iteratedFDeriv ℝ (d.d+1) w x h)| ≤ _
  rw [← mul_sub, abs_mul, abs_of_nonneg hc]
  apply (mul_le_mul_of_nonneg_left he hc).trans_eq
  rw [← hcρ, pow_succ ρ]
  field_simp

end HTOrbit.F
