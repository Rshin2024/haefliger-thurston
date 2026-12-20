import Family.WPInterface
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! The inner balls of a grid in dimension 2d give a uniform lower bound for its mean mass. -/
noncomputable section
namespace HTFamily
open Metric MeasureTheory Filter

theorem baseMass_pos (d : ℕ) [NeZero d] {β : ℝ} (hβ : 0 < β) : 0 < baseMass d β :=
  ENNReal.toReal_pos (measure_ball_pos volume (0 : E d) hβ).ne' measure_ball_lt_top.ne

private theorem grid_ball_volume {d : ℕ} (z : E d) {R : ℝ} (hR : 0 < R) :
    volume.real (ball z R) = R ^ (2*d) * baseMass d 1 := by
  rw [measureReal_def, Measure.addHaar_ball_of_pos volume z hR,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hR.le _),
    finrank_euclideanSpace_fin]
  rfl

theorem grid_mass {d : ℕ} [NeZero d] {n : ℕ} {x : E d} {r β a L : ℝ} {G : Grid d n}
    (hG : GridData x r β a L G) (hβ : 0 < β) :
    a^2 / 4 * baseMass d β ≤ centerObs G .mass := by
  have hi (i : Cell d n) : Integrable (fun y => G.bump i y ^ 2) volume := by
    apply ((hG.reg i).continuous.pow 2).integrable_of_hasCompactSupport
    apply HasCompactSupport.intro (isCompact_closedBall x r)
    intro y hy
    have hz : G.bump i y = 0 := by
      by_contra hn
      exact hy (hG.loc i (subset_tsupport _ hn))
    simp [hz]
  have hw : 0 < wh n ^ 8 := by unfold wh; positivity
  have hv (i : Cell d n) :
      ((wh n ^ 8)⁻¹)^(2*d) * baseMass d β ≤ ∫ y, G.bump i y ^ 2 := by
    let B := ball (G.center i) (β * (wh n ^ 8)⁻¹)
    calc
      _ = volume.real B := by
        rw [show baseMass d β = β^(2*d) * baseMass d 1 from grid_ball_volume 0 hβ]
        unfold B
        rw [grid_ball_volume _ (mul_pos hβ (inv_pos.mpr hw)), mul_pow,
          mul_comm (β^(2*d)) (((wh n ^ 8)⁻¹)^(2*d)), mul_assoc]
      _ = ∫ _ in B, (1 : ℝ) := by rw [setIntegral_const, smul_eq_mul, mul_one]
      _ = ∫ y in B, G.bump i y ^ 2 := by
        apply setIntegral_congr_fun measurableSet_ball
        intro y hy
        change (1 : ℝ) = G.bump i y ^ 2
        rw [hG.inner i y (mem_ball.mp hy), one_pow]
      _ ≤ _ := setIntegral_le_integral (hi i) (Eventually.of_forall fun y => sq_nonneg _)
  change a^2 / 4 * baseMass d β ≤ ∫ y, G.amp ^ 2 / 4 * ∑ i, G.bump i y ^ 2
  rw [hG.amp, integral_const_mul,
    integral_finsetSum _ (f := fun i y => G.bump i y ^ 2) (fun i _ => hi i)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans _ (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hv i))
  have hcard : (Fintype.card (Cell d n) : ℝ) = (wh n ^ 8)^(2*d) := by
    simp [Cell, I, wh]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard,
    ← mul_assoc, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hw.ne'), one_mul]

end HTFamily
