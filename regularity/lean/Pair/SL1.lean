import Pair.SShell
import Pair.SExt
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Ring

/-! # Translation of a Lipschitz test extended by zero -/
noncomputable section
namespace HTPair.S
open MeasureTheory Set
variable {d : Shape} {C : ℝ} {F : Freq d → ℝ}

private def lost (u : E d) := window d \ {x | x + u ∈ window d}

private theorem lost_meas (u : E d) : MeasurableSet (lost u) :=
  measurableSet_closedBall.diff
    (measurableSet_closedBall.preimage (measurable_id.add measurable_const))

private theorem lost_int (C : ℝ) (u : E d) :
    Integrable ((lost u).indicator (fun _ => C)) :=
  (integrableOn_const (measure_ne_top_of_subset sdiff_subset (mass_lt_top d).ne)).integrable_indicator
    (lost_meas u)

private theorem shift_dom (hC : 0 ≤ C) (h : Test C F) (u x : E d) :
    |ext0 F x - ext0 F (x+u)| ≤
      (window d).indicator (fun _ => C * ‖u‖) x +
      (lost u).indicator (fun _ => C) x +
      (lost (-u)).indicator (fun _ => C) (x+u) := by
  by_cases hx : x ∈ window d
  · by_cases hy : x+u ∈ window d
    · have ht := h.2 ⟨x,hx⟩ ⟨x+u,hy⟩
      change |F ⟨x,hx⟩ - F ⟨x+u,hy⟩| ≤ C * dist x (x+u) at ht
      rw [dist_comm, dist_eq_norm, add_sub_cancel_left] at ht
      simpa [ext0, lost, indicator, hx, hy, -Metric.mem_closedBall] using ht
    · have ht := (h.1 ⟨x,hx⟩).trans (le_add_of_nonneg_left (mul_nonneg hC (norm_nonneg u)))
      simpa [ext0, lost, indicator, hx, hy, -Metric.mem_closedBall] using ht
  · by_cases hy : x+u ∈ window d
    · simpa [ext0, lost, indicator, hx, hy, -Metric.mem_closedBall] using h.1 ⟨x+u,hy⟩
    · simp [ext0, lost, indicator, hx, hy, -Metric.mem_closedBall]

/-- Overlap costs one Lipschitz increment. Each one-sided loss costs a boundary layer. -/
theorem ext_shift (hC : 1 ≤ C) (h : Test C F) (u : E d) :
    (∫ x, |ext0 F x - ext0 F (x+u)|) ≤
      C * (1 + 8*(d.n:ℝ)) * ‖u‖ * volume.real (window d) := by
  have hc : 0 ≤ C := zero_le_one.trans hC
  have hw : Integrable ((window d).indicator (fun _ => C * ‖u‖)) :=
    (integrableOn_const (mass_lt_top d).ne).integrable_indicator measurableSet_closedBall
  have hl := lost_int C u
  have hr := (lost_int C (-u)).comp_add_right u
  have hi := (h.ext_int.sub (h.ext_int.comp_add_right u)).abs
  refine (integral_mono hi ((hw.add hl).add hr) (shift_dom hc h u)).trans ?_
  rw [integral_add' (hw.add hl) hr, integral_add' hw hl,
    integral_add_right_eq_self ((lost (-u)).indicator (fun _ => C)) u,
    integral_indicator_const _ measurableSet_closedBall,
    integral_indicator_const _ (lost_meas u), integral_indicator_const _ (lost_meas (-u)),
    smul_eq_mul, smul_eq_mul, smul_eq_mul]
  have h₁ := mul_le_mul_of_nonneg_right (shell d u) hc
  have h₂ := mul_le_mul_of_nonneg_right (shell d (-u)) hc
  rw [norm_neg] at h₂
  exact (add_le_add (add_le_add le_rfl h₁) h₂).trans_eq (by ring)

end HTPair.S
