import Family.Base
import FiniteCritical.JetDistance

/-! A common support and jet bound for a compactly supported C^(d+1) diffeomorphism
and its inverse. -/
noncomputable section
namespace HTFamily.G

theorem has_ctrl {d : ℕ} (f : D d)
    (h : ∃ R : ℝ, Critical.Shift.Supported (Metric.closedBall (0 : E d) R) f)
    (hf : ContDiff ℝ (d+1 : ℕ) (f : E d → E d)) (hb : ContDiff ℝ (d+1 : ℕ) (f.symm : E d → E d)) :
    ∃ C : ℝ, ctrl C f := by
  obtain ⟨R, hs⟩ := h
  have forward := Critical.small_exact (r := d+1) (f := f) hs hf hb
  have backward := Critical.small_exact (r := d+1) (f := f⁻¹) hs.inv hb hf
  let C := max R (max (Critical.displacement (d+1) f) (Critical.displacement (d+1) f⁻¹))
  have hR : R ≤ C := le_max_left _ _
  have hF : Critical.displacement (d+1) f ≤ C :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hB : Critical.displacement (d+1) f⁻¹ ≤ C :=
    (le_max_right _ _).trans (le_max_right _ _)
  exact ⟨C, forward.mono hR hF, backward.mono hR hB⟩

end HTFamily.G
