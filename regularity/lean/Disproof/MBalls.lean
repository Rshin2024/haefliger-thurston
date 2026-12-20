import Disproof.Defs
import Mathlib.Tactic.Linarith

namespace HTNegative.M

/-- Disjoint closed balls along the first axis, with all radii positive. -/
theorem balls : ∃ (x : ℕ → E) (r : ℕ → ℝ),
    (∀ i, 0 < r i) ∧ (∀ i, ‖x i‖ + r i ≤ 1) ∧
    Pairwise (fun i j => Disjoint (Metric.closedBall (x i) (r i))
      (Metric.closedBall (x j) (r j))) := by
  let a (i : ℕ) := (1 / 2 : ℝ) ^ i
  let x (i : ℕ) := (a i / 2) • basis 0
  let r (i : ℕ) := a i / 8
  have ha (i : ℕ) : 0 < a i := pow_pos (by norm_num) i
  have hu (i : ℕ) : a i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have he : ‖basis 0‖ = 1 := by simp [basis]
  have hx (i : ℕ) : ‖x i‖ = a i / 2 := by
    dsimp only [x]
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (ha i).le (by norm_num)), he, mul_one]
  have sep {i j : ℕ} (h : i < j) :
      Disjoint (Metric.closedBall (x i) (r i)) (Metric.closedBall (x j) (r j)) := by
    have hs : a j ≤ a i * (1 / 2 : ℝ) := by
      simpa only [a, pow_succ] using
        (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num) (show i+1 ≤ j from h))
    apply Metric.closedBall_disjoint_closedBall
    rw [dist_eq_norm]
    apply lt_of_lt_of_le _ (norm_sub_norm_le (x i) (x j))
    rw [hx, hx]
    dsimp only [r]
    linarith only [ha i, hs]
  refine ⟨x, r, fun i => div_pos (ha i) (by norm_num), ?_, ?_⟩
  · intro i
    rw [hx]
    dsimp only [r]
    linarith only [hu i]
  · intro i j hij
    exact (lt_or_gt_of_ne hij).elim sep (fun h => (sep h).symm)

end HTNegative.M
