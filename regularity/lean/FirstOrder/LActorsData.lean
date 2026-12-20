import FirstOrder.LAction

/-! Simultaneous affine actions on the occupied parts of each row. -/
noncomputable section
namespace HTFirst.Local
open FiniteTransport Filter Metric

def GlobalMotion (n : ℕ) (δ : ℝ) : Prop :=
  ∀ {I : Type} (α : I → ℝ), (∀ i, 0 < α i) →
    (∀ i, |α i - 1| ≤ δ) →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ i in cofinite, |α i - 1| ≤ ε) →
      ∃ A : Actor n I, ∀ i x, x ∈ closedBall (0 : E n) 2 → A.toPerm i x = α i • x

def LocalMotion (n : ℕ) (δ : ℝ) : Prop :=
  ∀ {I T : Type} (active : I → T → Prop) (c v : I → T → E n) (B α : I → T → ℝ),
    (∀ i, Pairwise (fun s t => active i s → active i t →
      Disjoint (closedBall (c i s) (B i s)) (closedBall (c i t) (B i t)))) →
    (∀ i t, active i t → 0 < B i t ∧ B i t ≤ 1 ∧
      ‖c i t‖ + B i t ≤ 2 ∧ ‖v i t‖ ≤ B i t / 4 ∧ 0 < α i t ∧ |α i t - 1| ≤ δ) →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ z : I × T in cofinite,
      active z.1 z.2 → |α z.1 z.2 - 1| ≤ ε) →
      ∃ A : Actor n I, ∀ i t, active i t → ∀ x, x ∈ closedBall (c i t) (B i t / 2) →
        A.toPerm i x = c i t + v i t + α i t • (x - (c i t + v i t))

end HTFirst.Local
