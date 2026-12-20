import Orbit.FBase
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Derivatives of a product with two different length scales. -/
noncomputable section

namespace HTOrbit.F

open scoped ContDiff

variable {d : Shape} {m : ℕ} {b f : Scalar d} {B L ρ : ℝ} {x : E d}

/-- The binomial coefficients sum to 2^m when every Leibniz summand
    admits a common bound before applying its coefficient. -/
private theorem leibniz_bound (hb : ContDiff ℝ ∞ b) (hf : ContDiff ℝ ∞ f)
    {C : ℝ} (h : ∀ i ≤ m, ‖iteratedFDeriv ℝ i b x‖ *
        ‖iteratedFDeriv ℝ (m-i) f x‖ ≤ C) :
    ‖iteratedFDeriv ℝ m (fun y => b y * f y) x‖ ≤ (2:ℝ)^m * C := by
  refine (norm_iteratedFDeriv_mul_le hb hf x (n := m) (by simp)).trans ?_
  have hsum : (∑ i ∈ Finset.range (m+1), (m.choose i : ℝ)) = 2 ^ m := by
    exact_mod_cast Nat.sum_range_choose m
  rw [← hsum, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (h i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
    (by positivity)

/-- The crude estimate also applies in order zero. -/
theorem product_bound (hb : ContDiff ℝ ∞ b) (hf : ContDiff ℝ ∞ f)
    (hB : 1 ≤ B) (hL : 1 ≤ L) (hρ : L ≤ ρ)
    (hb' : ∀ i ≤ m, ‖iteratedFDeriv ℝ i b x‖ ≤ B * L^i)
    (hf' : ∀ i ≤ m, ‖iteratedFDeriv ℝ i f x‖ ≤ ρ^i) :
    ‖iteratedFDeriv ℝ m (fun y => b y * f y) x‖ ≤ (2:ℝ)^m * B * ρ^m := by
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have hρ0 := hL0.trans hρ
  rw [mul_assoc]
  apply leibniz_bound hb hf
  intro i hi
  refine (mul_le_mul (hb' i hi) (hf' _ (Nat.sub_le m i)) (norm_nonneg _) (by positivity)).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hB0
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hL0 hρ i) (pow_nonneg hρ0 (m-i))).trans
  rw [← pow_add, Nat.add_sub_of_le hi]

/-- Subtract the value of the first factor before applying Leibniz.
    The term with no derivative on that factor vanishes. -/
theorem product_remainder (hb : ContDiff ℝ ∞ b) (hf : ContDiff ℝ ∞ f)
    (hB : 1 ≤ B) (hL : 1 ≤ L) (hρ : L ≤ ρ)
    (hb' : ∀ i ≤ m, ‖iteratedFDeriv ℝ i b x‖ ≤ B * L^i)
    (hf' : ∀ i ≤ m, ‖iteratedFDeriv ℝ i f x‖ ≤ ρ^i) (hm : 1 ≤ m) :
    ‖iteratedFDeriv ℝ m (fun y => b y * f y) x - (b x) • iteratedFDeriv ℝ m f x‖ ≤
      (2:ℝ)^m * B * L * ρ^(m-1) := by
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have hρ0 := hL0.trans hρ
  let g : Scalar d := b - (fun _ => b x)
  have hg : ContDiff ℝ ∞ g := hb.sub contDiff_const
  have hgf : (fun y => g y * f y) = (fun y => b y * f y) - (b x) • f := by
    ext y
    exact sub_mul (b y) (b x) (f y)
  have hfm : ContDiff ℝ m f := hf.of_le (by simp)
  have hmul : ContDiff ℝ m (fun y => b y * f y) := (hb.of_le (by simp)).mul hfm
  have hs : ContDiff ℝ m ((b x) • f) := hfm.const_smul (b x)
  have he : iteratedFDeriv ℝ m (fun y => g y * f y) x =
      iteratedFDeriv ℝ m (fun y => b y * f y) x - (b x) • iteratedFDeriv ℝ m f x := by
    rw [hgf, iteratedFDeriv_sub hmul hs, Pi.sub_apply,
      iteratedFDeriv_const_smul_apply hfm.contDiffAt]
  rw [← he, mul_assoc ((2:ℝ)^m) B L, mul_assoc]
  apply leibniz_bound hg hf
  intro i hi
  by_cases h : i = 0
  · subst i
    rw [norm_iteratedFDeriv_zero, show g x = 0 by exact sub_self _, norm_zero, zero_mul]
    positivity
  · have hbi : ContDiff ℝ i b := hb.of_le (by simp)
    unfold g
    rw [iteratedFDeriv_sub hbi contDiff_const, iteratedFDeriv_const_of_ne h, sub_zero]
    refine (mul_le_mul (hb' i hi) (hf' _ (Nat.sub_le m i)) (norm_nonneg _) (by positivity)).trans ?_
    calc
      B * L^i * ρ^(m-i) = B * L * (L^(i-1) * ρ^(m-i)) := by
        have hp : L^i = L^(i-1) * L := by
          rw [← pow_succ, Nat.sub_add_cancel (show 1 ≤ i by omega)]
        rw [hp]
        ring
      _ ≤ B * L * (ρ^(i-1) * ρ^(m-i)) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hL0 hρ _) (by positivity)) (by positivity)
      _ = B * L * ρ^(m-1) := by rw [← pow_add, show i-1+(m-i) = m-1 by omega]

end HTOrbit.F

