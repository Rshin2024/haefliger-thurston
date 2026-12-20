import Pair.WSInterface

/-! # Fourier tests on the compact frequency window -/
noncomputable section
namespace HTPair.S
open MeasureTheory

variable {d : Shape}

def osc (v : E d) (F : Freq d → ℝ) : ℝ :=
  ∫ q, Real.cos (inner ℝ q.val v) * F q ∂law d

def ext0 (F : Freq d → ℝ) (x : E d) : ℝ := by
  classical
  exact if h : x ∈ window d then F ⟨x,h⟩ else 0

def cost (d : Shape) (C : ℝ) : ℝ :=
  Real.pi * C * (1 + 8*(d.n:ℝ))

def Test (C : ℝ) (F : Freq d → ℝ) : Prop :=
  (∀ q, |F q| ≤ C) ∧ (∀ q r, |F q - F r| ≤ C * dist q r)

def Empirical {α : Type} [Fintype α] (x : α → Freq d) (n : ℕ) (C η : ℝ) : Prop :=
  ∀ y z : E d, dist y z ≤ C → ∀ F : Fin n → Freq d → ℝ,
  (∀ k, Test C (F k)) →
  avg (fun k => |avg (fun i => Real.cos (inner ℝ (x i).val (band n k.val • (y-z))) * F k (x i)) -
    near n k.val y z * (∫ q, F k q ∂law d)|) ≤ η

end HTPair.S
