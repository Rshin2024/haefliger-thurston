import Family.WBase
import Family.CMat

noncomputable section
namespace HTFamily
open Filter
variable {d n : ℕ}

def ampT (A : Matrix d) (θ : E d) : Tensor d :=
  fun j => A.det * power (dual (trans A θ)) j

def sameCost (A : Matrix d) (θ : E d) : ℝ :=
  dot (ampT A θ) (ampT A θ) - A.det

structure ToneLaw {Ω : Type} [Fintype Ω] (n : ℕ) (C η : ℝ) (u : Ω → Tone d) : Prop where
  valid : ∀ b, Valid n (u b)
  zero : ∀ (i : Fin 2) (y : E d) (F : E d → ℝ),
    avg (fun b => (u b).eval i y * F (u b).θ) = 0
  energy : ∀ y, avg (fun b => ((u b).eval 0 y)^2) = 1/4
  equal : ∀ (i : Fin 2) (x y : E d),
    avg (fun b => (u b).eval i x * (u b).eval i y) =
    avg (fun b => (u b).eval 0 x * (u b).eval 0 y)
  diag : ∀ (i : Fin 2) (A : Matrix d), MatOK C A → ∀ x y, dist x y ≤ 1 →
    |avg (fun b => ((u b).eval i x * (u b).eval i y) * sameCost A (u b).θ)| ≤ η

def ToneExists (d : ℕ) : Prop :=
  ∀ C η : ℝ, 1 ≤ C → 0 < η →
    ∀ᶠ n : ℕ in atTop, ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω)
      (u : Ω → Tone d), ToneLaw n C η u

end HTFamily

