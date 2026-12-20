import Family.RLead
import Family.ASignal
import Family.CDet
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Integrability of the leading pullback term on the common support of a probe. -/
noncomputable section
namespace HTFamily
open MeasureTheory Metric

variable {d : ℕ}

theorem r_test_integrable {U : Probe d} {w : Weight d} (hw : lip w) (hu : good U)
    (n : ℕ) {V : E d → Tensor d} (hc : Continuous V) :
    Integrable (fun x => w n x * dot (V x) (U n x)) := by
  obtain ⟨cu, R, _, _, hs⟩ := hu
  have hd : Continuous (fun x => dot (V x) (U n x)) :=
    continuous_finsetSum _ fun j _ =>
      ((continuous_apply j).comp hc).mul ((continuous_apply j).comp (cu n))
  apply ((hw.continuous n).mul hd).integrable_of_hasCompactSupport
  apply HasCompactSupport.intro (isCompact_closedBall (0 : E d) R)
  intro x hx
  have out : R < ‖x‖ := by simpa [Metric.mem_closedBall] using hx
  simp [dot, hs n x out]

variable [NeZero d]

theorem r_lead_continuous {g h : Maps d} (hg : uniformD g) (hh : uniformD h) (n : ℕ) :
    Continuous (rLead (g n) (h n)) := by
  obtain ⟨_, _, fg⟩ := hg
  obtain ⟨_, _, fh⟩ := hh
  have hc := (fg n).log_regular.continuous_iteratedFDeriv'.comp (fh n).1.regular.continuous
  have hd := (fh n).1.regular.continuous_fderiv (by simp)
  refine continuous_pi fun l => ?_
  have hm : Continuous (fun x => fun j => fderiv ℝ (h n : E d → E d) x (basis (l j))) :=
    continuous_pi fun _ => hd.clm_apply continuous_const
  exact hc.eval hm

theorem r_lead_integrable {g h : Maps d} {w : Weight d} {U : Probe d}
    (hg : uniformD g) (hh : uniformD h) (hw : lip w) (hu : good U) (n : ℕ) :
    Integrable (fun x => w n x * dot (rLead (g n) (h n) x) (U n x)) :=
  r_test_integrable hw hu n (r_lead_continuous hg hh n)

end HTFamily
