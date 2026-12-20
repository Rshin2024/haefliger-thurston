import Range.AAddress

/-! # Separated finite coverings with uniform derivative scales -/
noncomputable section
namespace HTRange.A
open FiniteTransport Metric

variable {p n d B : ℕ}

structure Layer (g : Grid p n d B) (H : ℝ) (k : ℕ) where
  reps : Finset (Addr p)
  rep : Addr p → Addr p
  R : Addr p → ℝ
  legal : ∀ i ∈ reps, Legal B i
  mem : ∀ a, Legal B a → rep a ∈ reps
  fixed : ∀ i ∈ reps, rep i = i
  nearby : ∀ a, Legal B a → ∀ j, j + 3 ≤ k → Near B j a (rep a)
  scale : ∀ i ∈ reps, g.q^(k+1) ≤ R i
  sep : ∀ i ∈ reps, ∀ j ∈ reps, i ≠ j →
      4 * R i + 4 * R j < dist (g.center i) (g.center j)
  fit : ∀ a, Legal B a → dist (g.center a) (g.center (rep a)) + g.rad a ≤ 2 * R (rep a)
  head : ∀ i ∈ reps, i.1 ≤ k → R i = g.rad i ∧ ∀ a, Legal B a → rep a = i → a = i
  tail : ∀ i ∈ reps, k < i.1 → R i ≤ H * g.q^(k+1)

structure Separation (g : Grid p n d B) (H α C : ℝ) (P : ℕ → Addr p → E n) : Prop where
  big : 4 ≤ B
  bound : 1 ≤ C
  high : 10*C*16^((3^p)^2 : ℕ) ≤ H
  wide : 8*H*g.q < α
  gap : ∀ (k : ℕ) (a b : Addr p), Legal B a → Legal B b → ¬Grouped B k a b →
      α * g.q ^ min k (min a.1 b.1) ≤ dist (g.center a) (g.center b)
  near : ∀ (k : ℕ) (a : Addr p), Legal B a → k < a.1 →
      dist (g.center a) (P k a) ≤ 3*C*g.q^(k+1)
  same : ∀ (k : ℕ) (a b : Addr p), Legal B a → Legal B b → Grouped B k a b →
      status B k a = status B k b → P k a = P k b

end HTRange.A
