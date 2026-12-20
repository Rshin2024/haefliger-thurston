import Family.WBase

/-! A common mesh scale for grids of closed balls in Euclidean space. -/

noncomputable section
namespace HTFamily.F
open Metric

variable {d : ℕ}

private def gridOffset {m : ℕ} (s : ℝ) (i : I d → Fin m) : E d :=
  ∑ k : I d, EuclideanSpace.single k (((i k).val : ℝ) * s)

private theorem gridOffset_apply {m : ℕ} (s : ℝ) (i : I d → Fin m) (k : I d) :
    gridOffset s i k = ((i k).val : ℝ) * s := by
  simp [gridOffset, WithLp.ofLp_sum, Finset.sum_apply]

private theorem gridGap {m : ℕ} {i j : Fin m} {s : ℝ} (hs : 0 ≤ s) (hij : i ≠ j) :
    s ≤ dist ((i.val : ℝ) * s) ((j.val : ℝ) * s) := by
  rw [Real.dist_eq]
  have hv : i.val ≠ j.val := fun h => hij (Fin.ext h)
  rcases lt_or_gt_of_ne hv with h | h
  · have h' : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
    exact le_trans (by linarith [mul_le_mul_of_nonneg_right h' hs]) (neg_le_abs _)
  · have h' : (j.val : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
    exact le_trans (by linarith [mul_le_mul_of_nonneg_right h' hs]) (le_abs_self _)

private theorem gridSeparated {m : ℕ} {s : ℝ} (hs : 0 ≤ s)
    {i j : I d → Fin m} (hij : i ≠ j) :
    s ≤ dist (gridOffset s i) (gridOffset s j) := by
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hij
  apply le_trans (gridGap hs hk)
  simpa only [gridOffset_apply] using
    PiLp.dist_apply_le (gridOffset s i) (gridOffset s j) k

private theorem gridBound {m : ℕ} {s : ℝ} (hs : 0 ≤ s) (i : I d → Fin m) :
    ‖gridOffset s i‖ ≤ (Fintype.card (I d) : ℝ) * ((m : ℝ) * s) := by
  unfold gridOffset
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _k : I d, ((m : ℝ) * s) := by
      apply Finset.sum_le_sum
      intro k _
      rw [PiLp.norm_single, Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hs)]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (i k).isLt.le) hs
    _ = _ := by simp

variable [NeZero d]

/-- Every level, including the singleton grid, fits in the prescribed ball. -/
theorem gridCenters (x : E d) (r : ℝ) (hr : 0 < r) :
    ∃ h : ℝ, 0 < h ∧ ∀ n : ℕ, ∃ centers : Cell d n → E d,
      (Pairwise fun i j =>
        Disjoint (closedBall (centers i) (2*h / (wh n)^8))
                 (closedBall (centers j) (2*h / (wh n)^8))) ∧
      ∀ i, closedBall (centers i) (2*h / (wh n)^8) ⊆ closedBall x r := by
  have hcard : 0 < (Fintype.card (I d) : ℝ) := by
    rw [Fintype.card_fin]
    exact_mod_cast Nat.mul_pos (by decide : 0 < 2) (NeZero.pos d)
  have hden : 0 < 2 + (Fintype.card (I d) : ℝ) * 5 := by linarith
  let h := r / (2 + (Fintype.card (I d) : ℝ) * 5)
  have hh : 0 < h := div_pos hr hden
  have htotal : (2 + (Fintype.card (I d) : ℝ) * 5) * h = r := by
    unfold h
    rw [mul_comm, div_mul_cancel₀ _ hden.ne']
  refine ⟨h, hh, fun n => ?_⟩
  have hL : 1 ≤ (wh n)^8 := one_le_pow₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  have hpos : 0 < (wh n)^8 := lt_of_lt_of_le zero_lt_one hL
  let s := 5 * h / (wh n)^8
  have hs : 0 ≤ s := by unfold s; positivity
  refine ⟨fun i => x + gridOffset s i, ?_, ?_⟩
  · intro i j hij
    apply closedBall_disjoint_closedBall
    rw [dist_add_left, ← add_div]
    apply lt_of_lt_of_le _ (gridSeparated hs hij)
    exact (div_lt_div_iff_of_pos_right hpos).mpr (by linarith)
  · intro i
    apply closedBall_subset_closedBall'
    rw [dist_eq_norm, add_sub_cancel_left]
    have hscale : (((2^n)^8 : ℕ) : ℝ) * s = 5*h := by
      have hcast : (((2^n)^8 : ℕ) : ℝ) = (wh n)^8 := by simp [wh]
      rw [hcast, mul_comm, show s = 5*h / (wh n)^8 from rfl, div_mul_cancel₀ _ hpos.ne']
    have bound := gridBound hs i
    rw [hscale] at bound
    have rad : 2*h / (wh n)^8 ≤ 2*h := div_le_self (by positivity) hL
    linarith

end HTFamily.F
