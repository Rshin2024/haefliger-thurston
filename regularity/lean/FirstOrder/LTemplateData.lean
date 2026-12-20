import FirstOrder.LAction

/-! Spacetime derivative bounds for compactly supported isotopies. -/
noncomputable section
namespace HTFirst.Local
open FiniteTransport Filter Metric
open scoped ContDiff Topology

abbrev Field (n : ℕ) := ℝ × E n → E n

def Jets {n : ℕ} (f : Field n) (a : ℝ) : Prop :=
  ∀ p, ‖f p‖ ≤ a ∧ ‖fderiv ℝ f p‖ ≤ a

structure Hat (n : ℕ) (K : ℝ) where
  f : E n → Field n
  regular : ∀ v, ContDiff ℝ 1 (f v)
  bound : ∀ v, ‖v‖ ≤ 1/4 → Jets (f v) K
  off : ∀ v t x, x ∉ closedBall (0 : E n) 1 → f v (t,x) = 0
  start : ∀ v x, f v (0,x) = 0
  inner : ∀ v x, x ∈ closedBall (0 : E n) (1/2) → f v (1,x) = x - v

structure Template (n : ℕ) (K : ℝ) where
  f : E n → E n → ℝ → ℝ → Field n
  regular : ∀ c v r a, 0 < r → ContDiff ℝ 1 (f c v r a)
  bound : ∀ c v r a, 0 < r → r ≤ 4 → ‖v‖ ≤ r/4 → Jets (f c v r a) (K * |a-1|)
  off : ∀ c v r a, 0 < r → ∀ t x, x ∉ closedBall c r → f c v r a (t,x) = 0
  start : ∀ c v r a, 0 < r → ∀ x, f c v r a (0,x) = 0
  inner : ∀ c v r a, 0 < r → ∀ x, x ∈ closedBall c (r/2) →
    x + f c v r a (1,x) = c + v + a • (x - (c + v))

structure Move (n : ℕ) (I : Type) where
  f : I → Field n
  regular : ∀ i, ContDiff ℝ 1 (f i)
  bounded : ∀ i, Jets (f i) (1/2)
  decays : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in cofinite, Jets (f i) ε
  support : ∀ i, ∃ R : ℝ, ∀ t x, R < ‖x‖ → f i (t,x) = 0
  start : ∀ i x, f i (0,x) = 0

end HTFirst.Local
