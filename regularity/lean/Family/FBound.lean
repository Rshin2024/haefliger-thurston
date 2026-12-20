import Family.FOscill
import Family.FProduct

/-! Scalar wave estimates at the top order and one order below it. -/
noncomputable section
namespace HTFamily.F

open FiniteOrderTools
open scoped ContDiff
variable {d : ℕ} [NeZero d] {a B L ρ p : ℝ} {b : Scalar d} {θ : E d}

omit [NeZero d] in
theorem atom_smooth (hb : ContDiff ℝ ∞ b) (a : ℝ) (θ : E d) (ρ p : ℝ) :
    ContDiff ℝ (d+1) (atom a b θ ρ p) := by
  have h : ContDiff ℝ ∞ (atom a b θ ρ p) :=
    contDiff_const.mul (hb.mul (oscill_contDiff θ ρ (phase (d+1) p)))
  exact h.of_le (by simp)

omit [NeZero d] in
theorem atom_size (ha : 0 ≤ a) (hb : ContDiff ℝ ∞ b)
    (hθ : ‖θ‖ = 1) (hB : 1 ≤ B) (hL : 1 ≤ L) (hρ : L ≤ ρ)
    (hb' : ∀ j ≤ d+1, ∀ x, ‖iteratedFDeriv ℝ j b x‖ ≤ B*L^j) :
    Rapid.Size (atom a b θ ρ p) (d+1) ((2:ℝ)^(d+1)*B*a) ∧
      Rapid.Size (atom a b θ ρ p) d ((2:ℝ)^(d+1)*B*a/ρ) := by
  have hρ1 := hL.trans hρ
  have hρ0 := zero_lt_one.trans_le hρ1
  have hB0 := zero_le_one.trans hB
  let f := oscill θ ρ (phase (d+1) p)
  have hf : ContDiff ℝ ∞ f := oscill_contDiff _ _ _
  have bound (n : ℕ) (hn : n ≤ d+1) :
      Rapid.Size (atom a b θ ρ p) n
        ((2:ℝ)^(d+1)*B*(a / ρ^(d+1) * ρ^n)) := by
    intro x j hj
    have hjd := hj.trans hn
    have hprod := product_bound (m := j) (x := x) hb hf hB hL hρ
      (fun i hi => hb' _ (hi.trans hjd) x)
      (fun i _ => norm_oscill_iteratedFDeriv_le i hθ hρ0.le (phase (d+1) p) x)
    have hd : ContDiffAt ℝ j (fun y => b y * f y) x :=
      ((hb.mul hf).of_le (by simp)).contDiffAt
    change ‖iteratedFDeriv ℝ j ((a / ρ^(d+1)) • (fun y => b y * f y)) x‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply hd, norm_smul, Real.norm_of_nonneg (by positivity)]
    apply (mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ a / ρ^(d+1))).trans
    rw [← mul_assoc, mul_comm (a / ρ^(d+1)), mul_assoc]
    exact mul_le_mul
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hjd) hB0)
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hρ1 hj) (by positivity))
      (by positivity) (by positivity)
  constructor
  · simpa only [div_mul_cancel₀ a (pow_ne_zero (d+1) hρ0.ne')] using bound (d+1) le_rfl
  · have he : a / ρ^(d+1) * ρ^d = a/ρ := by
      rw [pow_succ', div_mul_eq_div_div, div_mul_cancel₀ _ (pow_ne_zero d hρ0.ne')]
    simpa only [he, mul_div_assoc] using bound d (Nat.le_succ _)

end HTFamily.F

