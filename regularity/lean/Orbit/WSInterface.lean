import Orbit.WBase

/-! # Conditional scalar tone laws with a prescribed axis for each color -/
noncomputable section
namespace HTOrbit
open Filter
variable {d : Shape}

structure ToneLaw {Ω : Type} [Fintype Ω] (n : ℕ) (C η : ℝ)
    (u : Fin n → Ω → Tone d) : Prop where
  valid : ∀ k b, Valid n (u k b)
  idx : ∀ k b, (u k b).band = k.val
  zero : ∀ k i y, avg (fun b => (u k b).eval i y) = 0
  energy : ∀ k i y, avg (fun b => ((u k b).eval i y)^2) = (2*(d.p:ℝ))⁻¹
  close : ∀ k b, ‖(u k b).θ - basis (u k b).color‖ ≤ η
  far : ∀ i j x y, dist x y ≤ C →
    avg (fun k : Fin n => if 1 ≤ band n k.val * dist x y then
      |avg (fun b => (u k b).eval i x * (u k b).eval j y)| else 0) ≤ η

def ToneExists (d : Shape) : Prop :=
  ∀ C η : ℝ, 1 ≤ C → 0 < η →
    ∀ᶠ n : ℕ in atTop, ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω)
      (u : Fin n → Ω → Tone d), ToneLaw n C η u

end HTOrbit
