import FirstOrder.SBase
import FirstOrder.LActorsData

noncomputable section
namespace HTFirst.S
open FiniteTransport Filter Metric FiniteOrderTools.Assembly

variable {n : ℕ} {I D : Type}

structure Reserve (Q : I × D → ℝ) (δ : ℝ) (u : Site n I D) where
  B : I × D → ℝ
  ε : I × D → ℝ
  big : ∀ s, 0 < B s ∧ B s ≤ 1 ∧ ‖u.c s‖ + B s ≤ 2
  tiny : ∀ s, 0 < ε s ∧ ε s < 1 ∧ 2 * ε s ≤ δ
  sep : ∀ i, Pairwise fun a b =>
    Disjoint (closedBall (u.c (i,a)) (B (i,a))) (closedBall (u.c (i,b)) (B (i,b)))
  decay : ∀ a : ℝ, 0 < a → ∀ᶠ s in cofinite, ε s ≤ a
  pos : ∀ s, 0 < u.l s
  margin : ∀ s, u.l s * Q s ≤ ε s * B s / 64

structure Clock (n : ℕ) (I : Type) (δ : ℝ) where
  e : E n
  he : ‖e‖ = 1
  step : I → ℝ
  pos : ∀ i, 0 < step i
  le : ∀ i, step i ≤ 1
  act : ∀ h, Address.Allowed h → ∃ A : Local.Actor n I, ∀ i x,
    x ∈ closedBall (0 : E n) 2 → A.toPerm i x = radius (step i) h • x
  localAction : Local.LocalMotion n δ

end HTFirst.S

