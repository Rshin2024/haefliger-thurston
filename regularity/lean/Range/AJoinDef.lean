import Range.AAddress

/-! # Global extensions of the forward and reverse actions on legal slots -/
noncomputable section
namespace HTRange.A
open FiniteTransport

variable {p n d B : ℕ}

/-- Both maps realize the indicated change in slot coordinates wherever the
source and its target are legal. No inverse law outside the slots is required. -/
def Maps (g : Grid p n d B) (f : Addr p → Addr p) : Prop :=
  ∃ F G : E n → E n, ContDiff ℝ (d+1) F ∧ ContDiff ℝ (d+1) G ∧
    ∀ a, Legal B a → Legal B (f a) → ∀ x : E n, ‖x‖ ≤ 1 →
      F (g.chart a x) = g.chart (f a) x ∧ G (g.chart (f a) x) = g.chart a x

end HTRange.A
