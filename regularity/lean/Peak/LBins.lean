import Peak.LBinsLevel
import Peak.LGate

/-! # Finite dyadic Jacobian bins

The coefficients are differences of successive clipped ramps. The total
weight is the last ramp. Every active noninitial bin confines its input
between its scale and four times that scale.
-/

namespace Peak.Layer

theorem rise_zero {j : ℕ} {x : ℝ} (h : x ≤ level j) : rise j x = 0 :=
  clip_zero (sub_nonpos.mpr ((div_le_one (level_pos j)).mpr h))

theorem rise_one {j : ℕ} {x : ℝ} (h : 2 * level j ≤ x) : rise j x = 1 := by
  apply clip_one
  rw [le_sub_iff_add_le, le_div_iff₀ (level_pos j)]
  linarith

theorem rise_mem (j : ℕ) (x : ℝ) : rise j x ∈ Set.Icc 0 1 := clip_mem _

theorem rise_mono (x : ℝ) : Monotone (fun j => rise j x) := by
  intro j k hjk
  rcases le_total x 0 with hx|hx
  · exact (rise_zero (hx.trans (level_pos j).le)).trans_le (rise_mem k x).1
  · exact max_le_max le_rfl (min_le_min le_rfl
      (sub_le_sub (div_le_div_of_nonneg_left hx (level_pos k)
        (level_antitone hjk)) le_rfl))

theorem hat_mem (j : ℕ) (x : ℝ) : hat j x ∈ Set.Icc 0 1 := by
  cases j with
  | zero => rw [hat_zero]; exact rise_mem _ _
  | succ j =>
    rw [hat_succ]
    exact ⟨sub_nonneg.mpr (rise_mono x (Nat.le_succ j)),
      (sub_le_self _ (rise_mem j x).1).trans (rise_mem _ _).2⟩

theorem rise_lip {j q : ℕ} (hj : j ≤ q) (x y : ℝ) :
    |rise j x - rise j y| ≤ |x-y| / level q := by
  refine (clip_lip _ _).trans ?_
  rw [sub_sub_sub_cancel_right, ← sub_div, abs_div, abs_of_pos (level_pos j)]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (level_pos q) (level_antitone hj)

theorem hat_lip (q : ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ j : Fin (q+1), ∀ x y : ℝ, |hat j.val x - hat j.val y| ≤ K * |x-y| := by
  have hq := level_pos q
  refine ⟨2 / level q, (le_div_iff₀ hq).mpr (by linarith [level_le q]), ?_⟩
  rintro ⟨j,hj⟩ x y
  have h := Nat.le_of_lt_succ hj
  change |hat j x - hat j y| ≤ _
  rw [show 2 / level q * |x-y| = |x-y| / level q + |x-y| / level q by ring]
  cases j with
  | zero =>
    rw [hat_zero,hat_zero]
    exact (rise_lip h x y).trans (le_add_of_nonneg_right (div_nonneg (abs_nonneg _) hq.le))
  | succ j =>
    rw [hat_succ,hat_succ,sub_sub_sub_comm]
    exact (abs_sub _ _).trans (add_le_add (rise_lip h x y)
      (rise_lip (Nat.le_of_succ_le h) x y))

theorem hat_sum (q : ℕ) (x : ℝ) : (∑ j : Fin (q+1), hat j.val x) ≤ 1 := by
  rw [hat_telescope]
  exact (rise_mem q x).2

theorem hat_full {q : ℕ} {x : ℝ} (h : 2 * level q ≤ x) :
    (∑ j : Fin (q+1), hat j.val x) = 1 := by
  rw [hat_telescope, rise_one h]

theorem hat_lower {j : ℕ} {x : ℝ} (h : hat j x ≠ 0) : level j ≤ x := by
  by_contra! he
  apply h
  cases j with
  | zero => rw [hat_zero, rise_zero he.le]
  | succ j =>
    rw [hat_succ, rise_zero he.le,
      rise_zero (he.le.trans (level_antitone (Nat.le_succ j))), sub_self]

theorem hat_upper {j : ℕ} {x : ℝ} (h : hat j x ≠ 0) (hj : level j < 1) :
    x ≤ 4 * level j := by
  cases j with
  | zero => simp [level] at hj
  | succ j =>
    by_contra! he
    apply h
    have h1 : 2 * level (j+1) ≤ x := by linarith [level_pos (j+1)]
    have h2 : 2 * level j ≤ x := by linarith [level_succ j]
    rw [hat_succ, rise_one h1, rise_one h2, sub_self]

end Peak.Layer
