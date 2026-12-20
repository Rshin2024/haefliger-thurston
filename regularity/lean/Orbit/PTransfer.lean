import Orbit.PBlockDefs
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! The support ball is independent of the probe and the sampled tones. -/
namespace HTOrbit.P
open MeasureTheory Filter Metric

theorem transfer (d : Shape) (henv : Envelope d) (hi : Integrals d)
    (hc : PointClose d) : Transfer d := by
  intro x r β a L C J ε hr hβ ha hL hC hε
  let S := closedBall (0 : E d) (core x r C)
  have hv : 0 < volume.real S + 1 := by positivity
  obtain ⟨_,_,env⟩ := henv a C ha hC
  obtain ⟨δ,hδ,hu⟩ := hc x r β a L C J (ε / (volume.real S + 1))
    hr hβ ha hL hC (div_pos hε hv)
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hu] with n hn
  intro G hG z hz p q hpq k
  have off (y : E d) (hy : y ∉ S) : point p k z y - point q k z y = 0 := by
    have h : core x r C < ‖y‖ :=
      lt_of_not_ge fun b => hy (mem_closedBall_zero_iff.mpr b)
    rw [(env hG p k hz y).2 h, (env hG q k hz y).2 h, sub_self]
  rw [obs_eq,obs_eq,← integral_sub (hi hL hC hG p k hz) (hi hL hC hG q k hz),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero off, ← Real.norm_eq_abs]
  calc
    _ ≤ ε / (volume.real S + 1) * volume.real S := by
      apply norm_setIntegral_le_of_norm_le_const (isCompact_closedBall _ _).measure_lt_top
      intro y hy
      rw [Real.norm_eq_abs]
      exact hn hG z hz p q hpq k y hy
    _ ≤ ε / (volume.real S + 1) * (volume.real S + 1) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (div_nonneg hε.le hv.le)
    _ = ε := div_mul_cancel₀ _ hv.ne'

end HTOrbit.P
