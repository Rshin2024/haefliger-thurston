import Peak.WBase
import Peak.CMat

/-! # A finite family of conditional laws, one per dyadic frequency band -/
noncomputable section
namespace Peak
open Filter
variable {d : Shape}

structure ToneLaw {Ω : Type} [Fintype Ω] (n : ℕ) (C η : ℝ)
    (u : Fin n → Ω → Tone d) : Prop where
  valid : ∀ k b, Valid n (u k b)
  idx : ∀ k b, (u k b).band = k.val
  zero : ∀ k i y (F : E d → ℝ), avg (fun b => (u k b).eval i y * F (u k b).θ) = 0
  energy : ∀ k i y, avg (fun b => ((u k b).eval i y)^2) = (2*(d.p:ℝ))⁻¹
  polar : ∀ k A, MatOK C A →
    |avg (fun b => ‖dual (trans A (u k b).θ)‖ ^ d.n) - A.det⁻¹| ≤ η
  polar_sq : ∀ k i y A, MatOK C A →
    |avg (fun b => ((u k b).eval i y)^2 * ‖dual (trans A (u k b).θ)‖ ^ d.n) -
      (2*(d.p:ℝ))⁻¹ * A.det⁻¹| ≤ η
  far : ∀ i j A D, MatOK C A → MatOK C D → ∀ x y, dist x y ≤ C →
    avg (fun k : Fin n => if 1 ≤ band n k.val * dist x y then
      |avg (fun b => (u k b).eval i x * (u k b).eval j y *
        dot (ampT A (u k b).θ) (ampT D (u k b).θ))| else 0) ≤ η

def ToneExists (d : Shape) : Prop :=
  ∀ C η : ℝ, 1 ≤ C → 0 < η →
    ∀ᶠ n : ℕ in atTop, ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω)
      (u : Fin n → Ω → Tone d), ToneLaw n C η u

end Peak
