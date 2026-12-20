import Orbit.WGridInterface
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! A uniform positive lower bound for the masked mass of all the grid bumps. -/
noncomputable section
namespace HTOrbit.F
open Metric MeasureTheory Filter

variable {d : Shape} {n : ℕ} {x : E d} {r β a L : ℝ} {G : Grid d n}

theorem mass_pos (d : Shape) {β : ℝ} (hβ : 0 < β) :
    0 < volume.real (ball (0 : E d) β) :=
  ENNReal.toReal_pos (measure_ball_pos volume (0 : E d) hβ).ne' measure_ball_lt_top.ne

private theorem ball_volume (z : E d) {R : ℝ} (hR : 0 < R) :
    volume.real (ball z R) = R ^ d.n * volume.real (ball (0 : E d) 1) := by
  rw [measureReal_def, Measure.addHaar_ball_of_pos volume z hR,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hR.le _),
    finrank_euclideanSpace_fin]
  rfl

/-- At most one bump is nonzero, so even a nonlinear test splits pointwise. -/
private theorem test_sum (hG : GridData x r β a L G) (φ : ℝ → ℝ) (hφ : φ 0 = 0) :
    (fun y => φ (G.total y)) = fun y => ∑ i, φ (G.bump i y) := by
  funext y
  unfold Grid.total
  by_cases h : ∃ i, G.bump i y ≠ 0
  · obtain ⟨i, hi⟩ := h
    have hz (j : Cell d n) (hj : j ≠ i) : G.bump j y = 0 := by
      by_contra hn
      exact Set.disjoint_left.mp (hG.sep hj) (subset_tsupport _ hn) (subset_tsupport _ hi)
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) (fun j _ hj => hz j hj)]
    symm
    exact Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ hj => by rw [hz j hj, hφ]
  · push Not at h
    simp [h, hφ]

private def testMass (t : ℝ) : ℝ := max 0 (2*t - 1) * t^2

private theorem test_zero : testMass 0 = 0 := by simp [testMass]

private theorem test_integrable (hG : GridData x r β a L G) (i : Cell d n) :
    Integrable (fun y => testMass (G.bump i y)) volume := by
  have hc : Continuous testMass := by unfold testMass; fun_prop
  apply (hc.comp (hG.reg i).continuous).integrable_of_hasCompactSupport
  apply HasCompactSupport.intro (isCompact_closedBall x r)
  intro y hy
  have hz : G.bump i y = 0 := by
    by_contra hn
    exact hy (hG.loc i (subset_tsupport _ hn))
  exact (congrArg testMass hz).trans test_zero

/-- The inner plateaus give exactly the mass of one unscaled ball as a lower bound. -/
theorem total_mass (hG : GridData x r β a L G) (hβ : 0 < β) :
    volume.real (ball (0 : E d) β) ≤ ∫ y, max 0 (2 * G.total y - 1) * (G.total y)^2 := by
  have hw : 0 < wh n ^ 8 := by unfold wh; positivity
  have hv (i : Cell d n) :
      ((wh n ^ 8)⁻¹)^d.n * volume.real (ball (0 : E d) β) ≤
        ∫ y, testMass (G.bump i y) := by
    let B := ball (G.center i) (β * (wh n ^ 8)⁻¹)
    calc
      _ = volume.real B := by
        rw [ball_volume (0 : E d) hβ]
        unfold B
        rw [ball_volume _ (mul_pos hβ (inv_pos.mpr hw)), mul_pow,
          mul_comm (β^d.n) (((wh n ^ 8)⁻¹)^d.n), mul_assoc]
      _ = ∫ _ in B, (1 : ℝ) := by rw [setIntegral_const, smul_eq_mul, mul_one]
      _ = ∫ y in B, testMass (G.bump i y) := by
        apply setIntegral_congr_fun measurableSet_ball
        intro y hy
        change (1 : ℝ) = testMass (G.bump i y)
        rw [hG.inner i y (mem_ball.mp hy)]
        norm_num [testMass]
      _ ≤ _ := setIntegral_le_integral (test_integrable hG i) (Eventually.of_forall fun y =>
        mul_nonneg (le_max_left _ _) (sq_nonneg _))
  change _ ≤ ∫ y, testMass (G.total y)
  rw [test_sum hG testMass test_zero, integral_finsetSum _
    (f := fun i y => testMass (G.bump i y)) (fun i _ => test_integrable hG i)]
  apply le_trans _ (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hv i))
  have hcard : (Fintype.card (Cell d n) : ℝ) = (wh n ^ 8)^d.n := by
    simp [Cell, I, wh]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard,
    ← mul_assoc, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hw.ne'), one_mul]

theorem mass_lower {d : Shape} (β : ℝ) (hβ : 0 < β) :
    ∃ c : ℝ, 0 < c ∧ ∀ {n : ℕ} {G : Grid d n} {x : E d} {r a L : ℝ},
      GridData x r β a L G → c ≤ ∫ y, max 0 (2 * G.total y - 1) * (G.total y)^2 :=
  ⟨_, mass_pos d hβ, fun {_ _ _ _ _ _} hG => total_mass hG hβ⟩

end HTOrbit.F
