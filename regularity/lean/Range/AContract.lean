import Range.Address
import Range.GBase

/-! # Required chart geometry of the arithmetic grid -/
noncomputable section
namespace HTRange.Grid
open FiniteTransport Metric

variable {p n d B : ℕ}

structure Good (g : Grid p n d B) : Prop where
  sep : ∀ {a b : Addr p}, Legal B a → Legal B b → a ≠ b → Disjoint (g.slot a) (g.slot b)
  compact : ∀ S : Set (Addr p), (∀ a ∈ S, Legal B a) → IsCompact (g.K S)
  cover : ∀ S : Set (Addr p), (∀ a ∈ S, Legal B a) → Cover (g.K S)
  split : ∀ S D : Set (Addr p), (∀ a ∈ S, Legal B a) → Admissible B D →
    Disjoint (g.K (S ∩ D)) (g.K (S \ D))
  move : ∀ w : Addr p, ∃ F G : E n → E n, ContDiff ℝ (d+1) F ∧ ContDiff ℝ (d+1) G ∧
    ∀ a, Legal B a → Legal B (join B a w) → ∀ x : E n, ‖x‖ ≤ 1 →
      F (g.chart a x) = g.chart (join B a w) x ∧ G (g.chart (join B a w) x) = g.chart a x

end HTRange.Grid
