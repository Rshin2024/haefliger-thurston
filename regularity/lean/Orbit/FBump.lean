import Orbit.Base
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! A single compact profile controls every derivative used in the cell estimates. -/
noncomputable section
namespace HTOrbit.F

open Metric
open scoped ContDiff

/-- Smooth cutoffs on the cell scale, with a uniform bound through order d+1. -/
theorem scaled_bump (d : Shape) (β : ℝ) (hβ : 0 < β) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ H : ℝ, 1 ≤ H → ∀ z : E d, ∃ b : Scalar d,
      ContDiff ℝ ∞ b ∧
      (∀ x, 0 ≤ b x) ∧ (∀ x, |b x| ≤ 1) ∧
      (∀ x ∈ closedBall z (β / H ^ 8), b x = 1) ∧
      (∀ x, x ∉ closedBall z (2 * β / H ^ 8) → b x = 0) ∧
      (∀ j : ℕ, j ≤ d.d + 1 → ∀ x, ‖iteratedFDeriv ℝ j b x‖ ≤ B * (H ^ 8) ^ j) := by
  let φ : ContDiffBump (0 : E d) :=
    ⟨β, 2 * β, hβ, by rw [two_mul]; exact lt_add_of_pos_right _ hβ⟩
  have bounded (j : ℕ) : ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ j φ x‖ ≤ C :=
    (φ.hasCompactSupport.iteratedFDeriv j).exists_bound_of_continuous
      ((φ.contDiff (n := j)).continuous_iteratedFDeriv le_rfl)
  let A (j : Fin (d.d + 2)) : ℝ := (bounded j.val).choose
  obtain ⟨C, hC⟩ := (Set.finite_range A).bddAbove
  refine ⟨max 1 C, le_max_left _ _, ?_⟩
  intro H hH z
  have hL : 0 < H ^ 8 := pow_pos (lt_of_lt_of_le zero_lt_one hH) _
  let b : Scalar d := fun x => φ (H ^ 8 • (x - z))
  have hn (x : E d) : ‖H ^ 8 • (x - z)‖ = dist x z * H ^ 8 := by
    rw [norm_smul, Real.norm_of_nonneg hL.le, ← dist_eq_norm, mul_comm]
  refine ⟨b, φ.contDiff.comp ((contDiff_id.sub contDiff_const).const_smul (H ^ 8)),
    fun _ => φ.nonneg, ?_, ?_, ?_, ?_⟩
  · intro x
    have h : 0 ≤ b x := φ.nonneg
    rw [abs_of_nonneg h]
    exact φ.le_one
  · intro x hx
    apply φ.one_of_mem_closedBall
    rw [mem_closedBall, dist_zero_right, hn]
    exact (le_div_iff₀ hL).mp (mem_closedBall.mp hx)
  · intro x hx
    apply φ.zero_of_le_dist
    rw [dist_zero_right, hn]
    exact (div_le_iff₀ hL).mp (le_of_not_ge (fun h => hx (mem_closedBall.mpr h)))
  · intro j hj x
    let i : Fin (d.d + 2) := ⟨j, Nat.lt_succ_of_le hj⟩
    have hA : A i ≤ C := hC (Set.mem_range_self i)
    unfold b
    rw [iteratedFDeriv_comp_sub (f := fun y => φ (H ^ 8 • y)),
      iteratedFDeriv_comp_const_smul (H ^ 8) (φ.contDiff (n := j)),
      norm_smul, Real.norm_of_nonneg (pow_nonneg hL.le j), mul_comm]
    exact mul_le_mul_of_nonneg_right
      (((bounded j).choose_spec _).trans (hA.trans (le_max_right 1 C))) (pow_nonneg hL.le j)

end HTOrbit.F
