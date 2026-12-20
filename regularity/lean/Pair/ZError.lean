import Pair.ZDefs
import Pair.ZIntegrable
import Pair.WRead
import Pair.CSignal
import Pair.CEntry
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Uniform continuity of the skew observations in the mask on a fixed ball. -/
noncomputable section
namespace HTPair
open MeasureTheory Metric

variable {d : Shape} {N : ℕ → ℕ} {G : ∀ m, Grid d (N m)}
    {z : ∀ m, Cell d (N m) → Tone d} {x : E d} {r β amp L : ℝ} {g b : Maps d}

/-- The evaluation only samples mask errors on the common support of the logarithmic jets.
The same radius and constant work for all stages, colors and tensor coordinates. -/
theorem z_error (hG : ∀ m, GridData x r β amp L (G m))
    (hz : ∀ m t, Valid (N m) (z m t)) (hg : uniformD g) (hb : uniformD b) :
    ∃ R B : ℝ, 0 < R ∧ 0 < B ∧ ∀ (m : ℕ) (W V : Mask d) (ε : ℝ), 0 < ε →
      (∀ k, k < N m → Continuous (Function.uncurry (W k))) →
      (∀ k, k < N m → Continuous (Function.uncurry (V k))) →
      (∀ k, k < N m → ∀ y, ‖y‖ ≤ R → ∀ q, |W k y q - V k y q| ≤ ε) →
      ∀ (i : Fin d.p) (l : Ind d) (j : I d),
        |zObs (G m) (z m) i (g m) (b m) W l j -
          zObs (G m) (z m) i (g m) (b m) V l j| ≤ B * ε := by
  obtain ⟨_, R, hR, hform, hoff⟩ := hg.good
  obtain ⟨Cg, _, cg⟩ := hg
  obtain ⟨C, hC, cb⟩ := hb
  have hR' := zero_lt_one.trans_le hR
  have hC' := zero_lt_one.trans_le hC
  let K := R * (|amp| * (2 * (C + 1)))
  let vol := volume.real (closedBall (0 : E d) R)
  have hK : 0 ≤ K := by unfold K; positivity
  have hv : 0 ≤ vol := measureReal_nonneg
  refine ⟨R, K * vol + 1, hR', by positivity, ?_⟩
  intro m W V ε he hw hv' hd i l j
  let F (U : Mask d) (y : E d) :=
    form (g m) y l * (G m).read (z m) i (b m) (zScale (b m) j U) y
  have hs (y : E d) (hy : y ∉ closedBall (0 : E d) R) : F W y - F V y = 0 := by
    rw [mem_closedBall_zero_iff, not_le] at hy
    have h0 : form (g m) y l = 0 := congrFun (hoff m y hy) l
    simp only [F, h0, zero_mul, sub_self]
  change |(∫ y, F W y) - ∫ y, F V y| ≤ _
  have iw : Integrable (F W) := z_integrable (hG m) (hz m) (cg m) (cb m) hw i l j
  have iv : Integrable (F V) := z_integrable (hG m) (hz m) (cg m) (cb m) hv' i l j
  rw [← integral_sub iw iv, ← setIntegral_eq_integral_of_forall_compl_eq_zero hs,
    ← Real.norm_eq_abs]
  refine le_trans (b := (K * ε) * vol) ?_ ?_
  · apply norm_setIntegral_le_of_norm_le_const (isCompact_closedBall _ _).measure_lt_top
    intro y hy
    have hyR := mem_closedBall_zero_iff.mp hy
    have hf : |form (g m) y l| ≤ R := by
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm (form (g m) y) l).trans (hform m y)
    have hdiff (k : ℕ) (hk : k < N m) (q : Freq d) :
        |zScale (b m) j W k y q - zScale (b m) j V k y q| ≤ 2 * (C + 1) * ε := by
      rw [zScale, zScale, ← mul_sub, abs_mul]
      exact mul_le_mul (z_trans_bound (cb m) y q j) (hd k hk y hyR q)
        (abs_nonneg _) (by positivity)
    have hr := (hG m).read_sub (hz m) i (b m) (W := zScale (b m) j W)
      (V := zScale (b m) j V) y (by positivity : 0 ≤ 2 * (C + 1) * ε) hdiff
    simp only [F, Real.norm_eq_abs, ← mul_sub, abs_mul]
    exact (mul_le_mul hf hr (abs_nonneg _) hR'.le).trans_eq (by unfold K; ring)
  · rw [mul_right_comm K ε vol]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) he.le

end HTPair
