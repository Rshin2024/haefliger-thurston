import Pair.Dynamics
import Mathlib.MeasureTheory.Measure.Prod

/-! The measured data before and after passing to scalar coefficients. -/
noncomputable section
namespace HTPair
open MeasureTheory
variable {d : Shape}

def Longitudinal (ξ : E d) (v : Tensor d) : Prop :=
  ∀ (i : Ind d) (l : Fin d.d) (j : I d),
    ξ j * v i = ξ (i l) * v (Function.update i l j)

variable {G : Type} [Group G]

structure TensorData (P : Dynamics d G) (F : Fin d.p → G) (flatG : G → Prop) where
  V : G → Fin d.p → P.Y → G → Freq d → Tensor d
  V_meas : ∀ g i a j, Measurable (fun x : P.Y × Freq d => V g i x.1 a x.2 j)
  V_tie : ∀ g i a b, ∀ᵐ x ∂P.μ.prod (law d),
    P.tie x.1 a b → V g i x.1 a x.2 = V g i x.1 b x.2
  V_mul : ∀ g h i a, ∀ᵐ x ∂P.μ.prod (law d), V (g*h) i x.1 a x.2 =
    V h i x.1 a x.2 + pull (P.A h x.1) (V g i (P.T h x.1) (a*h⁻¹) x.2)
  V_flat : ∀ g, flatG g → ∀ i a, ∀ᵐ x ∂P.μ.prod (law d), V g i x.1 a x.2 = 0
  energy : ∀ g i j, ∃ w : P.Y × Freq d → ℝ, Integrable w (P.μ.prod (law d)) ∧
    ∀ᵐ x ∂P.μ.prod (law d), ∀ S : Finset G,
      (∀ a ∈ S, ∀ b ∈ S, P.tie x.1 a b → a = b) →
        (∑ a ∈ S, (V g i x.1 a x.2 j)^2) ≤ w x
  hit : ∀ i j a, ∀ᵐ x ∂P.μ.prod (law d),
    i = j → P.tie x.1 a 1 → V (F i) j x.1 a x.2 = P.b x.1 • power (unit d x.2)
  miss : ∀ i j a, ∀ᵐ x ∂P.μ.prod (law d),
    ¬ (i = j ∧ P.tie x.1 a 1) → V (F i) j x.1 a x.2 = 0
  long : ∀ g i a, ∀ᵐ x ∂P.μ.prod (law d),
    Longitudinal (trans (P.A a x.1) x.2.val) (V g i x.1 a x.2)

structure Coeffs (P : Dynamics d G) (F : Fin d.p → G) (flatG : G → Prop) where
  V : G → Fin d.p → P.Y → G → Freq d → ℝ
  V_meas : ∀ g i a, Measurable (fun x : P.Y × Freq d => V g i x.1 a x.2)
  V_tie : ∀ g i a b, ∀ᵐ x ∂P.μ.prod (law d),
    P.tie x.1 a b → V g i x.1 a x.2 = V g i x.1 b x.2
  V_mul : ∀ g h i a, ∀ᵐ x ∂P.μ.prod (law d), V (g*h) i x.1 a x.2 =
    V h i x.1 a x.2 + V g i (P.T h x.1) (a*h⁻¹) x.2
  V_flat : ∀ g, flatG g → ∀ i a, ∀ᵐ x ∂P.μ.prod (law d), V g i x.1 a x.2 = 0
  energy : ∀ g i, ∃ w : P.Y × Freq d → ℝ, Integrable w (P.μ.prod (law d)) ∧
    ∀ᵐ x ∂P.μ.prod (law d), ∀ S : Finset G,
      (∀ a ∈ S, ∀ b ∈ S, P.tie x.1 a b → a = b) →
        (∑ a ∈ S, (‖trans (P.A a x.1) x.2.val‖^d.d * V g i x.1 a x.2)^2) ≤ w x
  hit : ∀ i j a, ∀ᵐ x ∂P.μ.prod (law d),
    i = j → P.tie x.1 a 1 → V (F i) j x.1 a x.2 = P.b x.1
  miss : ∀ i j a, ∀ᵐ x ∂P.μ.prod (law d),
    ¬ (i = j ∧ P.tie x.1 a 1) → V (F i) j x.1 a x.2 = 0

end HTPair
