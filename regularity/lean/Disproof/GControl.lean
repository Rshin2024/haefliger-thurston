import Disproof.Defs
import FiniteCritical.JetDistance

/-! A common support and jet bound for a compactly supported C² diffeomorphism
and its inverse. -/
noncomputable section
namespace HTNegative.G

theorem has_ctrl (f : D)
    (h : ∃ R : ℝ, Critical.Shift.Supported (Metric.closedBall (0 : E) R) f)
    (hf : ContDiff ℝ 2 (f : E → E)) (hb : ContDiff ℝ 2 (f.symm : E → E)) :
    ∃ C : ℝ, ctrl C f := by
  obtain ⟨R, hs⟩ := h
  have forward := Critical.small_exact (r := 2) (f := f) hs hf hb
  have backward := Critical.small_exact (r := 2) (f := f⁻¹) hs.inv hb hf
  let C := max R (max (Critical.displacement 2 f) (Critical.displacement 2 f⁻¹))
  have hR : R ≤ C := le_max_left _ _
  have hF : Critical.displacement 2 f ≤ C :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hB : Critical.displacement 2 f⁻¹ ≤ C :=
    (le_max_right _ _).trans (le_max_right _ _)
  exact ⟨C, forward.mono hR hF, backward.mono hR hB⟩

end HTNegative.G
