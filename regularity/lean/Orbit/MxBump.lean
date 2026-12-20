import Orbit.FTotal
import Orbit.MxBand

/-! The spatial cutoff varies on a coarser scale than the proximity test. -/
noncomputable section
namespace HTOrbit.Mx
open Filter
open scoped Topology

variable {d : Shape} {n : ℕ} {G : Grid d n} {x : E d} {r β a L : ℝ}

/-- The band threshold controls the distance whenever the proximity is positive. -/
theorem near_pos_dist {k : ℕ} {y z : E d} (h : 0 < near n k y z) :
    wh n ^ 10 * dist y z ≤ (n : ℝ) + 1 := by
  have hpos : 0 < 1 - band n k * dist y z / ((n:ℝ)+1) :=
    lt_of_not_ge fun e => (not_le_of_gt h) (max_le le_rfl e)
  have hband : wh n ^ 10 ≤ band n k :=
    le_mul_of_one_le_right (by unfold wh; positivity)
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
  have hdist := (div_lt_iff₀ (by positivity : 0 < (n:ℝ)+1)).mp (sub_pos.mp hpos)
  rw [one_mul] at hdist
  exact (mul_le_mul_of_nonneg_right hband dist_nonneg).trans hdist.le

theorem near_total_sharp (hG : GridData x r β a L G) (hL : 1 ≤ L) (k : ℕ) (y z : E d) :
    near n k y z * |G.total y - G.total z| ≤ L * ((n:ℝ)+1) / wh n ^ 2 := by
  have hw : 0 < wh n := by unfold wh; positivity
  have hpos := zero_le_one.trans hL
  rcases (near_nonneg n k y z).eq_or_lt with h | h
  · rw [← h, zero_mul]
    positivity
  apply le_trans (mul_le_of_le_one_left (abs_nonneg _) (near_le_one n k y z))
  apply (hG.total_lip y z).trans
  rw [le_div_iff₀ (by positivity)]
  calc
    _ = L * (wh n ^ 10 * dist y z) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (near_pos_dist h) hpos

theorem near_total (hG : GridData x r β a L G) (hL : 1 ≤ L) (k : ℕ) (y z : E d) :
    near n k y z * |G.total y - G.total z| ≤ 2 * L * ((n:ℝ)+1) / wh n ^ 2 := by
  have hw : 0 < wh n := by unfold wh; positivity
  have hpos := zero_le_one.trans hL
  apply (near_total_sharp hG hL k y z).trans
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hpos one_le_two) (by positivity))
    (sq_nonneg _)

private theorem cast_succ_le_wh (n : ℕ) : (n:ℝ) + 1 ≤ wh n := by
  unfold wh
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, pow_succ]
    linarith [Nat.cast_nonneg (α := ℝ) n]

theorem near_total_tendsto (L : ℝ) (hL : 1 ≤ L) :
    Tendsto (fun n : ℕ => 2 * L * ((n:ℝ)+1) / wh n ^ 2) atTop (𝓝 0) := by
  have hw : Tendsto wh atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)
  have hpos := zero_le_one.trans hL
  refine squeeze_zero (fun n => by unfold wh; positivity) (fun n => ?_)
    (show Tendsto (fun n => 2 * L / wh n) atTop (𝓝 0) from tendsto_const_nhds.div_atTop hw)
  have hn : 0 < wh n := by unfold wh; positivity
  calc
    _ ≤ 2 * L * wh n / wh n ^ 2 := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (cast_succ_le_wh n) (by positivity)) (sq_nonneg _)
    _ = _ := by field_simp

end HTOrbit.Mx
