import Gap.Base

/-! Scalar trace input and arithmetic conventions. -/
noncomputable section
namespace Gap
open MeasureTheory

def trc (N : ℝ) (A : Mat ℝ) : ℝ :=
  N * ∫ u, cut u * ∫ x, |A.den x|⁻¹ * haar N u (A.mob x) * haar N u x

def word {I : Type} (M : I → Mat ℤ) : (k : ℕ) → Bool → (Fin k → I) → Mat ℤ
  | 0, _, _ => 1
  | k+1, s, l => (if s then (M (l 0)).adj else M (l 0)) * word M k (!s) (fun i => l i.succ)

def powerTrace {I : Type} [Fintype I] (p j : ℕ) (M : I → Mat ℤ) (N : ℝ) :=
  avg fun l : Fin (2*j) → I => trc N ((word M (2*j) true l).normalize ((p:ℝ)^j))

structure Letters {I : Type} [Fintype I] (p : ℕ) (M : I → Mat ℤ) (δ : ℝ) : Prop where
  prime : p.Prime
  det : ∀ i, (M i).det = p
  inj : Function.Injective M
  left : ∀ i j, (((M i).adj * M j).normalize p).Near δ
  right : ∀ i j, ((M i * (M j).adj).normalize p).Near δ

end Gap
