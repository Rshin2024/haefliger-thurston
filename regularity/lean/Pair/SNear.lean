import Pair.SExt
import Orbit.WDyad
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Comparison of the oscillatory integral with the proximity mark. -/
namespace HTPair.S
open MeasureTheory Filter

private theorem osc_zero_diff {d : Shape} {C : ℝ} {F : Freq d → ℝ}
    (hC : 1 ≤ C) (h : Test C F) (v : E d) :
    |osc v F - (∫ q, F q ∂law d)| ≤ C * (2 * ‖v‖) := by
  have hc : Continuous (fun q : Freq d => Real.cos (inner ℝ q.val v) * F q) :=
    (Real.continuous_cos.comp (continuous_subtype_val.inner continuous_const)).mul h.continuous
  have hi := hc.integrable_of_hasCompactSupport (μ := law d) (HasCompactSupport.of_compactSpace _)
  rw [osc, ← integral_sub hi h.int]
  have hp : ∀ᵐ q ∂law d, ‖Real.cos (inner ℝ q.val v) * F q - F q‖ ≤ C * (2 * ‖v‖) := by
    refine Eventually.of_forall fun q => ?_
    rw [Real.norm_eq_abs, ← sub_one_mul, abs_mul, mul_comm]
    refine mul_le_mul (h.1 q) ?_ (abs_nonneg _) (zero_le_one.trans hC)
    have hcos := Real.abs_cos_sub_cos_le (inner ℝ q.val v) 0
    rw [Real.cos_zero, sub_zero] at hcos
    exact hcos.trans ((abs_real_inner_le_norm q.val v).trans
      (mul_le_mul_of_nonneg_right (norm_freq q).2 (norm_nonneg v)))
  simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const hp

theorem osc_near {d : Shape} {C : ℝ} {F : Freq d → ℝ} (hC : 1 ≤ C) (h : Test C F)
    (n k : ℕ) (y z : E d) :
    |osc (band n k • (y-z)) F - near n k y z * (∫ q, F q ∂law d)| ≤
      C * HTOrbit.bandLoss n k (dist y z) +
      (if 1 ≤ band n k * dist y z then |osc (band n k • (y-z)) F| else 0) := by
  have hb : 0 ≤ band n k := by unfold band wh; positivity
  have hs : 0 ≤ band n k * dist y z := mul_nonneg hb dist_nonneg
  have hm : |∫ q, F q ∂law d| ≤ C := by
    have hp : ∀ᵐ q ∂law d, ‖F q‖ ≤ C :=
      Eventually.of_forall fun q => by rw [Real.norm_eq_abs]; exact h.1 q
    simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
      norm_integral_le_of_norm_le_const hp
  have h0 : 0 ≤ near n k y z := le_max_left _ _
  have h1 : near n k y z ≤ 1 :=
    max_le zero_le_one (sub_le_self _ (div_nonneg hs (by positivity)))
  have hloss : HTOrbit.bandLoss n k (dist y z) =
      if band n k * dist y z < 1 then 3 * (band n k * dist y z)
      else if band n k * dist y z ≤ (n : ℝ)+1 then 1 else 0 := rfl
  rw [hloss]
  by_cases hsmall : band n k * dist y z < 1
  · rw [ite_eq_left hsmall, ite_eq_right (not_le.mpr hsmall), add_zero]
    have hdiff := osc_zero_diff hC h (band n k • (y-z))
    rw [norm_smul, Real.norm_of_nonneg hb, ← dist_eq_norm] at hdiff
    have ht : 1 - near n k y z ≤ band n k * dist y z := by
      have he := div_le_self hs (by simp : 1 ≤ (n:ℝ)+1)
      exact sub_le_comm.mp ((sub_le_sub_left he _).trans (le_max_right 0 _))
    have he : |(∫ q, F q ∂law d) - near n k y z * (∫ q, F q ∂law d)| ≤
        (band n k * dist y z) * C := by
      rw [← one_sub_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr h1)]
      exact mul_le_mul ht hm (abs_nonneg _) hs
    refine (abs_sub_le _ (∫ q, F q ∂law d) _).trans ?_
    exact (add_le_add hdiff he).trans_eq (by ring)
  · rw [ite_eq_right hsmall, ite_eq_left (le_of_not_gt hsmall)]
    split
    · rw [mul_one, add_comm C]
      refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
      rw [abs_mul, abs_of_nonneg h0]
      exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans hm
    · rename_i hlarge
      have hp : 0 < (n:ℝ)+1 := by positivity
      have hzero : near n k y z = 0 :=
        max_eq_left (sub_nonpos.mpr ((le_div_iff₀ hp).mpr
          (by rw [one_mul]; exact (lt_of_not_ge hlarge).le)))
      rw [hzero, zero_mul, sub_zero, mul_zero, zero_add]

end HTPair.S
