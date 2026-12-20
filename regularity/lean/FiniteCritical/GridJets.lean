import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Scaled derivative estimates for a finite product

Keep one common spatial scale in all factors. The product estimate costs
at most a factor of two to the derivative order for each multiplication.
-/

noncomputable section
namespace Critical.GridBuild

open Set Metric
open scoped ContDiff

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {r : ℕ} {s a b : ℝ} {f g : X → ℝ}

/-- Control of the global derivatives of a scalar field at a given length scale. -/
structure Bounds (r : ℕ) (s a : ℝ) (f : X → ℝ) : Prop where
  smooth : ContDiff ℝ r f
  nonneg : 0 ≤ a
  estimate : ∀ x j, j ≤ r → ‖iteratedFDeriv ℝ j f x‖ ≤ a / s ^ j

namespace Bounds

theorem raise (hf : Bounds r s a f) (hs : 0 < s) (hab : a ≤ b) : Bounds r s b f :=
  ⟨hf.smooth, hf.nonneg.trans hab, fun x j hj =>
    (hf.estimate x j hj).trans (div_le_div_of_nonneg_right hab (pow_nonneg hs.le _))⟩

theorem one (r : ℕ) (hs : 0 < s) : Bounds r s 1 (fun _ : X => 1) := by
  refine ⟨contDiff_const, zero_le_one, ?_⟩
  intro x j _
  by_cases h : j = 0
  · subst j
    simp [norm_iteratedFDeriv_zero]
  · rw [iteratedFDeriv_const_of_ne h, Pi.zero_apply, norm_zero]
    positivity

theorem one_sub (hf : Bounds r s a f) (hs : 0 < s) :
    Bounds r s (1 + a) (fun x => 1 - f x) := by
  refine ⟨contDiff_const.sub hf.smooth, add_nonneg zero_le_one hf.nonneg, ?_⟩
  intro x j hj
  have hj' : (j : ℕ∞ω) ≤ r := by exact_mod_cast hj
  change ‖iteratedFDeriv ℝ j ((fun _ : X => (1:ℝ)) - f) x‖ ≤ _
  rw [iteratedFDeriv_sub contDiff_const (hf.smooth.of_le hj'), Pi.sub_apply, add_div]
  exact (norm_sub_le ..).trans <| add_le_add
    ((one (X := X) r hs).estimate x j hj) (hf.estimate x j hj)

theorem mul (hf : Bounds r s a f) (hg : Bounds r s b g) (hs : 0 < s) :
    Bounds r s ((2:ℝ)^r * a * b) (fun x => f x * g x) := by
  have ha := hf.nonneg
  have hb := hg.nonneg
  refine ⟨hf.smooth.mul hg.smooth, by positivity, ?_⟩
  intro x j hj
  have hj' : (j : ℕ∞ω) ≤ r := by exact_mod_cast hj
  refine (norm_iteratedFDeriv_mul_le hf.smooth hg.smooth x (n := j) hj').trans ?_
  have hsum : (∑ k ∈ Finset.range (j+1), (j.choose k : ℝ)) = 2 ^ j := by
    exact_mod_cast Nat.sum_range_choose j
  calc
    _ ≤ ∑ k ∈ Finset.range (j+1), (j.choose k : ℝ) * (a * b / s ^ j) := by
      apply Finset.sum_le_sum
      intro k hk
      have hkj : k ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h₁ := hf.estimate x k (hkj.trans hj)
      have h₂ := hg.estimate x (j-k) ((Nat.sub_le j k).trans hj)
      apply (mul_le_mul h₁ h₂ (norm_nonneg _) (by positivity)).trans
      rw [div_mul_div_comm, ← pow_add, Nat.add_sub_of_le hkj]
    _ = 2 ^ j * (a * b / s ^ j) := by rw [← Finset.sum_mul, hsum]
    _ ≤ 2 ^ r * (a * b / s ^ j) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) (by positivity)
    _ = _ := by ring

theorem prod {J : Type*} (t : Finset J) (u : J → X → ℝ)
    (hs : 0 < s) (h : ∀ i ∈ t, Bounds r s a (u i)) :
    Bounds r s (((2:ℝ)^r * a) ^ t.card) (fun x => ∏ i ∈ t, u i x) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using one (X := X) r hs
  | @insert i t hi ih =>
    have head := h i (Finset.mem_insert_self _ _)
    have tail := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    simp only [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ']
    exact head.mul tail hs

/-- Rescale a unit bump to radius a, but estimate at a possibly larger, comparable
length s. This permits all factors indexed by neighbors to share one denominator. -/
theorem rescale {A : ℝ} (hf : Bounds r 1 A f) (c : X) (ha : 0 < a) (hs : 0 < s)
    (hsa : s ≤ 8 * a) :
    Bounds r s (A * 8 ^ r) (fun x => f (a⁻¹ • (x - c))) := by
  have hA := hf.nonneg
  refine ⟨hf.smooth.comp ((contDiff_id.sub contDiff_const).const_smul _),
    by positivity, ?_⟩
  intro x j hj
  have hj' : (j : ℕ∞ω) ≤ r := by exact_mod_cast hj
  rw [iteratedFDeriv_comp_sub (f := fun y => f (a⁻¹ • y)),
    iteratedFDeriv_comp_const_smul _ (hf.smooth.of_le hj')]
  rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (a⁻¹)^j)]
  have h := hf.estimate (a⁻¹ • (x-c)) j hj
  rw [one_pow, div_one] at h
  apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (a⁻¹)^j)).trans
  rw [inv_pow, ← div_eq_inv_mul, div_le_div_iff₀ (pow_pos ha j) (pow_pos hs j)]
  calc
    A * s ^ j ≤ A * (8 * a) ^ j :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.le hsa j) hA
    _ = A * 8 ^ j * a ^ j := by rw [mul_pow, mul_assoc]
    _ ≤ A * 8 ^ r * a ^ j := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hj) hA) (by positivity)

end Bounds
end Critical.GridBuild
