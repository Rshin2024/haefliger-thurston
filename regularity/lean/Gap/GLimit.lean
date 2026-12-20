import Gap.GUpper
import Gap.GCompact
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Convergence of interval energies on real L²

The nonnegative error satisfies the parallelogram identity. This gives
a uniform approximation bound using only the diagonal estimates for B.
-/
noncomputable section
namespace Gap
open MeasureTheory Filter
open scoped Topology

private lemma compact_approx (x : H) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (y : H) (f : ℝ → ℝ), Continuous f ∧ HasCompactSupport f ∧
      ⇑y =ᵐ[volume] f ∧ ‖x-y‖ ≤ δ := by
  obtain ⟨f,hs,he,hf,hm⟩ := (Lp.memLp x).exists_hasCompactSupport_eLpNorm_sub_le
    (by norm_num) (ENNReal.ofReal_pos.mpr hδ).ne'
  refine ⟨hm.toLp f, f, hf, hs, hm.coeFn_toLp, ?_⟩
  rw [← dist_eq_norm, Lp.dist_edist, ← Lp.toLp_coeFn x (Lp.memLp x), Lp.edist_toLp_toLp]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq (ENNReal.toReal_ofReal hδ.le)

private lemma defect_bound {N : ℝ} (hN : 0 < N) (x y : H) :
    ‖x‖^2 - B N x x ≤ 2 * (‖y‖^2 - B N y y) + 2 * ‖x-y‖^2 := by
  have right (u v w : H) : B N u (v+w) = B N u v + B N u w := by
    rw [B_comm N u (v+w), B_add_left, B_comm N v u, B_comm N w u]
  have subL (u v w : H) : B N (u-v) w = B N u w - B N v w := by
    rw [eq_sub_iff_add_eq, ← B_add_left, sub_add_cancel]
  have subR (u v w : H) : B N u (v-w) = B N u v - B N u w := by
    rw [eq_sub_iff_add_eq, ← right, sub_add_cancel]
  have quad (u v : H) : B N (u+v) (u+v) + B N (u-v) (u-v) =
      2 * (B N u u + B N v v) := by
    simp only [B_add_left, right, subL, subR]
    ring
  have hp := parallelogram_law_with_norm ℝ (x-y) y
  have hb := quad (x-y) y
  rw [sub_add_cancel] at hp hb
  linarith only [hp, hb, B_le hN (x-y-y), B_nonneg hN (x-y)]

/-- Dyadic interval energies converge to total square mass on all of real L². -/
theorem tendsto_B (x : H) : Tendsto (fun j : ℕ => B ((2:ℝ)^j) x x) atTop (𝓝 (‖x‖^2)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨y,f,hf,hs,hy,hd⟩ := compact_approx x
    (show 0 < Real.sqrt (ε/8) by positivity)
  have he : ‖x-y‖^2 ≤ ε/8 :=
    (pow_le_pow_left₀ (norm_nonneg _) hd 2).trans_eq (Real.sq_sqrt (by positivity))
  filter_upwards [Metric.tendsto_nhds.mp (tendsto_B_compact y f hf hs hy) (ε/4) (by positivity)] with j hj
  have hN : 0 < (2:ℝ)^j := by positivity
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (B_le hN x))]
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (B_le hN y))] at hj
  linarith only [he,hj,hε,defect_bound hN x y]

end Gap
