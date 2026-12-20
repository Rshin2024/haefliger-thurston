import Family.PBasis
import Disproof.SQuant

namespace HTFamily.P
open Metric

/-- A finite net with sites inside the ball. Each occupied coordinate bin
contributes one of its points, and empty bins use the origin. -/
theorem probe_grid {d : ℕ} [NeZero d] {R t : ℝ} (hR : 1 ≤ R) (ht : 0 < t) (hu : t ≤ 1) :
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ (4 * N d * R) / t ∧
      ∃ site : (I d → Fin m) → E d,
        (∀ j, site j ∈ closedBall (0 : E d) R) ∧
        ∀ x ∈ closedBall (0 : E d) R, ∃ j, dist x (site j) ≤ t := by
  have hN : 1 ≤ N d := by
    unfold N
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (2 * d))
  have hn := zero_lt_one.trans_le hN
  obtain ⟨m, hm, bound, q, hq⟩ := HTNegative.probe_quant hR (div_pos ht hn)
    ((div_le_one hn).mpr (hu.trans hN))
  rw [div_div_eq_mul_div, mul_right_comm (4 : ℝ) R (N d)] at bound
  let code : E d → I d → Fin m := fun x i => q (x i)
  have rep (j : I d → Fin m) :
      ∃ y ∈ closedBall (0 : E d) R,
        (∃ x ∈ closedBall (0 : E d) R, code x = j) → code y = j := by
    by_cases h : ∃ x ∈ closedBall (0 : E d) R, code x = j
    · obtain ⟨x, hx, e⟩ := h
      exact ⟨x, hx, fun _ => e⟩
    · exact ⟨0, mem_closedBall_self (zero_le_one.trans hR), fun e => (h e).elim⟩
  let site := fun j => (rep j).choose
  have hs (j) : site j ∈ closedBall (0 : E d) R := (rep j).choose_spec.1
  refine ⟨m, hm, bound, site, hs, ?_⟩
  intro x hx
  refine ⟨code x, ?_⟩
  have he : code (site (code x)) = code x :=
    (rep (code x)).choose_spec.2 ⟨x, hx, rfl⟩
  have coord {y : E d} (hy : y ∈ closedBall (0 : E d) R) (i : I d) : |y i| ≤ R := by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le y i).trans (mem_closedBall_zero_iff.mp hy)
  have hdist (i : I d) : dist (x i) (site (code x) i) ^ 2 ≤ (t / N d) ^ 2 := by
    refine pow_le_pow_left₀ dist_nonneg ?_ 2
    rw [Real.dist_eq]
    exact hq _ _ (coord hx i) (coord (hs (code x)) i) (congrFun he.symm i)
  rw [EuclideanSpace.dist_eq, Real.sqrt_le_left ht.le]
  calc
    _ ≤ ∑ _i : I d, (t / N d) ^ 2 := Finset.sum_le_sum (fun i _ => hdist i)
    _ = N d * (t / N d) ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fin]
    _ = t * (t / N d) := by rw [sq, ← mul_assoc, mul_div_cancel₀ _ hn.ne']
    _ ≤ t ^ 2 := by
      rw [sq]
      exact mul_le_mul_of_nonneg_left (div_le_self ht.le hN) ht.le

end HTFamily.P
