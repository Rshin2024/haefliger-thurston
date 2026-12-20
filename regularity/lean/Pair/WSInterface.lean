import Pair.WObs

/-! # Frequency-dependent two-color observations -/
noncomputable section
namespace HTPair
open Filter MeasureTheory
variable {d : Shape}

structure ToneLaw {Ω : Type} [Fintype Ω] (n : ℕ) (C η : ℝ)
    (u : Fin n → Ω → Tone d) : Prop where
  valid : ∀ k b, Valid n (u k b)
  idx : ∀ k b, (u k b).band = k.val
  zero : ∀ k i y (F : Freq d → ℝ), avg (fun b => (u k b).eval i y * F (u k b).q) = 0
  pair : ∀ i x y, dist x y ≤ C → ∀ F : Fin n → Freq d → ℝ,
    (∀ k q, |F k q| ≤ C) → (∀ k q r, |F k q - F k r| ≤ C * dist q r) →
    avg (fun k => |avg (fun b => (u k b).eval i x * (u k b).eval i y * F k (u k b).q) -
      (2*(d.p:ℝ))⁻¹ * near n k.val x y * (∫ q, F k q ∂law d)|) ≤ η

def ToneExists (d : Shape) : Prop :=
  ∀ C η : ℝ, 1 ≤ C → 0 < η →
    ∀ᶠ n : ℕ in atTop, ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω)
      (u : Fin n → Ω → Tone d), ToneLaw n C η u

end HTPair
