import Gap.Targets

/-! Uniform scalar estimate for the normalized product words. -/
namespace Gap

def TraceBound (X : ℝ) : Prop :=
  ∀ {I : Type} [Fintype I] [Nonempty I] {p j : ℕ} {M : I → Mat ℤ} {δ c N : ℝ},
    Letters p M δ → 0 < δ → δ ≤ 1/10 →
    0 < c → c ≤ 1 → c * (p:ℝ) ≤ Fintype.card I → 2 ≤ j →
    X^400 ≤ N → N ≤ X^401 → X^800 ≤ (p:ℝ)^j → (p:ℝ)^j ≤ X^801 →
    (4:ℝ)^j ≤ X → (4 / c^2)^j ≤ X → powerTrace p j M N ≤ 1/X^16

end Gap
