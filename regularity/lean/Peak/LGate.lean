import Peak.LData
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Tactic.Linarith

/-!
# Scalar estimates for the near and far gates

The gates have disjoint nonzero sets. Their total mass is one below the
first threshold and above the final threshold, endpoints included.
-/

namespace Peak.Layer

theorem clip_mem (x : ℝ) : clip x ∈ Set.Icc 0 1 :=
  ⟨le_max_left .., max_le zero_le_one (min_le_left ..)⟩

theorem clip_lip (x y : ℝ) : |clip x - clip y| ≤ |x-y| := by
  unfold clip
  refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
  simpa only [sub_self, abs_zero, max_eq_right (abs_nonneg (x-y))] using
    abs_min_sub_min_le_max 1 x 1 y

theorem clip_zero {x : ℝ} (hx : x ≤ 0) : clip x = 0 :=
  max_eq_left ((min_le_right 1 x).trans hx)

theorem clip_one {x : ℝ} (hx : 1 ≤ x) : clip x = 1 := by
  rw [clip,min_eq_left hx,max_eq_right zero_le_one]

theorem gate_mem (b : Bool) (x : ℝ) : gate b x ∈ Set.Icc 0 1 := by
  cases b <;> exact clip_mem _

theorem gate_lip (b : Bool) (x y : ℝ) : |gate b x - gate b y| ≤ |x-y| := by
  cases b
  · refine (clip_lip (x/4-1) (y/4-1)).trans ?_
    apply abs_le.mpr
    constructor <;> linarith [le_abs_self (x-y),neg_le_abs (x-y),abs_nonneg (x-y)]
  · refine (clip_lip (2-x) (2-y)).trans ?_
    rw [show 2-x-(2-y) = y-x by ring, abs_sub_comm]

theorem gate_sum (x : ℝ) : (∑ b : Bool, gate b x) ≤ 1 := by
  rw [Fintype.sum_bool]
  rcases le_total x 4 with hx|hx
  · have h : gate false x = 0 := clip_zero (by linarith : x/4-1 ≤ 0)
    rw [h,add_zero]
    exact (gate_mem true x).2
  · have h : gate true x = 0 := clip_zero (by linarith : 2-x ≤ 0)
    rw [h,zero_add]
    exact (gate_mem false x).2

theorem gate_full (x : ℝ) (h : x ≤ 1 ∨ 8 ≤ x) : (∑ b : Bool, gate b x) = 1 := by
  rw [Fintype.sum_bool]
  rcases h with h|h
  · have ht : gate true x = 1 := clip_one (by linarith : 1 ≤ 2-x)
    have hf : gate false x = 0 := clip_zero (by linarith : x/4-1 ≤ 0)
    rw [ht,hf,add_zero]
  · have ht : gate true x = 0 := clip_zero (by linarith : 2-x ≤ 0)
    have hf : gate false x = 1 := clip_one (by linarith : 1 ≤ x/4-1)
    rw [ht,hf,zero_add]

theorem gate_near {x : ℝ} (h : gate true x ≠ 0) : x < 2 := by
  by_contra hx
  exact h (clip_zero (by linarith : 2-x ≤ 0))

theorem gate_far {x : ℝ} (h : gate false x ≠ 0) : 4 < x := by
  by_contra hx
  exact h (clip_zero (by linarith : x/4-1 ≤ 0))

theorem base_eq {x : ℝ} (h : x ≤ 1) : base x = max 0 (2*x - 1) := by
  rw [base,clip,min_eq_right (by linarith : 2*x-1 ≤ 1)]

theorem base_floor {x : ℝ} (h : base x ≠ 0) : 1/2 ≤ x := by
  by_contra hx
  exact h (clip_zero (by linarith : 2*x-1 ≤ 0))

end Peak.Layer
