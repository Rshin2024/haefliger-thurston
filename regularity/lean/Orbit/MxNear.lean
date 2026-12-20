import Orbit.MxBand

/-! # The clipped scaled distance

The complement of the proximity weight satisfies the triangle inequality.
Composing both points with an actor of Lipschitz constant at most C, C ≥ 1,
increases this complement by a factor of at most C, uniformly in the band.
-/

namespace HTOrbit.Mx
variable {d : Shape}

theorem near_self (n k : ℕ) (x : E d) : near n k x x = 1 := by
  simp [near]

theorem near_symm (n k : ℕ) (x y : E d) : near n k x y = near n k y x := by
  rw [near, near, dist_comm x y]

private theorem gap_upper (n k : ℕ) (x y : E d) :
    1 - near n k x y ≤ band n k * dist x y / ((n:ℝ)+1) :=
  sub_le_comm.mpr (le_max_right _ _)

private theorem gap_of_pos {n k : ℕ} {x y : E d} (h : 0 < near n k x y) :
    1 - near n k x y = band n k * dist x y / ((n:ℝ)+1) := by
  unfold near at h ⊢
  rw [max_eq_right (lt_of_not_ge (fun he => (not_le_of_gt h) (max_le le_rfl he))).le,
    sub_sub_cancel]

theorem near_tri (n k : ℕ) (x y z : E d) :
    1 - near n k x z ≤ (1 - near n k x y) + (1 - near n k y z) := by
  rcases (near_nonneg n k x y).eq_or_lt with hxy | hxy
  · rw [← hxy, sub_zero]
    exact (sub_le_self _ (near_nonneg _ _ _ _)).trans
      (le_add_of_nonneg_right (sub_nonneg.mpr (near_le_one _ _ _ _)))
  rcases (near_nonneg n k y z).eq_or_lt with hyz | hyz
  · rw [← hyz, sub_zero]
    exact (sub_le_self _ (near_nonneg _ _ _ _)).trans
      (le_add_of_nonneg_left (sub_nonneg.mpr (near_le_one _ _ _ _)))
  rw [gap_of_pos hxy, gap_of_pos hyz, ← add_div, ← mul_add]
  exact (gap_upper _ _ _ _).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (dist_triangle x y z) (by unfold band wh; positivity))
    (by positivity))

theorem near_lip (n k : ℕ) (f : E d → E d) {C : ℝ} (hC : 1 ≤ C)
    (hf : ∀ x y, dist (f x) (f y) ≤ C * dist x y) (x y : E d) :
    1 - near n k (f x) (f y) ≤ C * (1 - near n k x y) := by
  rcases (near_nonneg n k x y).eq_or_lt with hxy | hxy
  · rw [← hxy, sub_zero, mul_one]
    exact (sub_le_self _ (near_nonneg _ _ _ _)).trans hC
  rw [gap_of_pos hxy, ← mul_div_assoc, mul_left_comm C]
  exact (gap_upper _ _ _ _).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hf x y) (by unfold band wh; positivity))
    (by positivity))

end HTOrbit.Mx
