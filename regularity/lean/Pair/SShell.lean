import Pair.SBase
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Algebra.Order.Ring.Pow

/-! One-sided loss of volume under translation of the frequency window. -/

noncomputable section
namespace HTPair.S
open MeasureTheory Metric

private theorem shell_sub (d : Shape) (h : E d) :
    window d \ {x | x + h ∈ window d} ⊆ window d \ closedBall (center d) (1/4 - ‖h‖) := by
  rintro x ⟨hx, hn⟩
  refine ⟨hx, fun hxu => hn ?_⟩
  change dist (x+h) (center d) ≤ 1/4
  refine (dist_triangle (x+h) x (center d)).trans ?_
  rw [dist_eq_norm, add_sub_cancel_left]
  linarith only [mem_closedBall.mp hxu]

private theorem shell_scale (d : Shape) (r : ℝ) (hr : r ≤ 1/4) :
    volume.real (closedBall (center d) (1/4 - r)) =
      (1 - 4*r)^d.n * volume.real (window d) := by
  unfold window
  rw [Measure.addHaar_real_closedBall volume (center d) (sub_nonneg.mpr hr),
    Measure.addHaar_real_closedBall volume (center d) (by norm_num : (0:ℝ) ≤ 1/4),
    finrank_euclideanSpace_fin, ← mul_assoc, ← mul_pow]
  rw [show (1 - 4*r) * (1/4) = 1/4 - r by ring]

theorem shell (d : Shape) (h : E d) :
    volume.real (window d \ {x | x + h ∈ window d}) ≤
      4 * (d.n : ℝ) * ‖h‖ * volume.real (window d) := by
  have hfin : volume (window d) ≠ ⊤ := (mass_lt_top d).ne
  by_cases small : ‖h‖ ≤ 1/4
  · let U := closedBall (center d) (1/4 - ‖h‖)
    have hu : U ⊆ window d := closedBall_subset_closedBall (sub_le_self _ (norm_nonneg _))
    have sub : window d \ {x | x + h ∈ window d} ⊆ window d \ U := shell_sub d h
    have scale : volume.real U = (1 - 4*‖h‖)^d.n * volume.real (window d) :=
      shell_scale d ‖h‖ small
    have bern : 1 - (1 - 4*‖h‖)^d.n ≤ 4 * (d.n : ℝ) * ‖h‖ := by
      have h0 : (-1:ℝ) ≤ 1 - 4*‖h‖ := by linarith
      linarith only [one_add_mul_sub_le_pow h0 d.n]
    refine (measureReal_mono sub (measure_ne_top_of_subset Set.sdiff_subset hfin)).trans ?_
    rw [measureReal_sdiff hu measurableSet_closedBall hfin, scale]
    simpa only [sub_mul, one_mul] using
      (mul_le_mul_of_nonneg_right bern (measureReal_nonneg (μ := volume) (s := window d)))
  · refine (measureReal_mono Set.sdiff_subset hfin).trans ?_
    apply le_mul_of_one_le_left measureReal_nonneg
    have hn : (1 : ℝ) ≤ d.n := by exact_mod_cast d.hn
    have h1 : 1 ≤ 4 * ‖h‖ := by linarith
    rw [mul_right_comm]
    exact one_le_mul_of_one_le_of_one_le h1 hn

end HTPair.S
