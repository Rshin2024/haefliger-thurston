import Orbit.WObs

/-!
# Binary limits of the dyadic proximity weights

Doubling a frequency bounds the next proximity by the square of the current
one. The resulting defect estimate telescopes over the entire band list.
-/

noncomputable section
namespace HTOrbit.Mx

variable {d : Shape}

theorem near_nonneg (n k : ℕ) (x y : E d) : 0 ≤ near n k x y :=
  le_max_left _ _

theorem near_le_one (n k : ℕ) (x y : E d) : near n k x y ≤ 1 := by
  unfold near
  refine max_le zero_le_one (sub_le_self _ ?_)
  unfold band wh
  positivity

theorem near_succ_le_sq (n k : ℕ) (x y : E d) :
    near n (k+1) x y ≤ near n k x y ^ 2 := by
  have h : 1 - band n k * dist x y / ((n:ℝ)+1) ≤ near n k x y := le_max_right _ _
  have e : band n (k+1) * dist x y / ((n:ℝ)+1) =
      2 * (band n k * dist x y / ((n:ℝ)+1)) := by
    simp only [band, wh, pow_succ]
    ring
  refine max_le (sq_nonneg _) ?_
  rw [e]
  nlinarith only [h, sq_nonneg (1 - near n k x y)]

theorem near_sum (n : ℕ) (x y : E d) :
    (∑ k : Fin n, near n k.val x y * (1 - near n k.val x y)) ≤ 1 := by
  let w : ℕ → ℝ := fun k => near n k x y
  rw [Fin.sum_univ_eq_sum_range (fun k => near n k x y * (1 - near n k x y))]
  calc
    _ ≤ ∑ k ∈ Finset.range n, -(w (k+1) - w k) := by
      apply Finset.sum_le_sum
      intro k _
      unfold w
      nlinarith only [near_succ_le_sq n k x y]
    _ = w 0 - w n := by rw [Finset.sum_neg_distrib, Finset.sum_range_sub, neg_sub]
    _ ≤ 1 := (sub_le_self _ (near_nonneg n n x y)).trans (near_le_one n 0 x y)

theorem near_avg (n : ℕ) (x y : E d) :
    avg (fun k : Fin n => near n k.val x y * (1 - near n k.val x y)) ≤ 2 / (n:ℝ) := by
  rw [avg, Fintype.card_fin]
  exact div_le_div_of_nonneg_right ((near_sum n x y).trans one_le_two) (Nat.cast_nonneg _)

end HTOrbit.Mx
