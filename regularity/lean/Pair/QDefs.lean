import Pair.Profile
import Pair.VBase

/-! # The cotangent action and its channel weights -/
noncomputable section
namespace HTPair
open MeasureTheory Set
open scoped ENNReal
variable {d : Shape} {G : Type} [Group G] {F : Fin d.p → G} {flatG : G → Prop}

def density (d : Shape) (ξ : E d) : ℝ := 1 + ‖ξ‖ ^ d.d

def scaled (d : Shape) : Measure (E d) := (mass d)⁻¹ • volume

namespace Dynamics
variable (P : Dynamics d G)

abbrev X := P.Y × E d

def measure : Measure P.X := P.μ.prod (scaled d)

def cov (a : G) (y : P.Y) (ξ : E d) : E d := trans (P.A a⁻¹ (P.T a y)) ξ

def lift (a : G) (x : P.X) : P.X := (P.T a x.1,P.cov a x.1 x.2)

def J (a : G) (y : P.Y) : ℝ := (P.A a y).det

def rate (a : G) (x : P.X) : ℝ :=
  density d x.2 / (Real.sqrt (P.J a x.1) * density d (P.cov a x.1 x.2))

def point (x : P.Y × Freq d) : P.X := (x.1,x.2.val)

def weight (a : G) (y : P.Y) (q : Freq d) := P.rate a (y,q.val)

end Dynamics

namespace Coeffs
variable {P : Dynamics d G} (D : Coeffs P F flatG)

open scoped Classical in
def Kraw (j : G × Fin d.p) (x : P.X) (a : G) : ℝ :=
  if h : P.cov a x.1 x.2 ∈ window d then
    density d x.2 / Real.sqrt (P.J a x.1) * D.V j.1 j.2 x.1 a ⟨_,h⟩
  else 0

def OK (j : G × Fin d.p) (x : P.X) : Prop :=
  (∀ a b, P.tie x.1 a b → D.Kraw j x a = D.Kraw j x b) ∧
    ∃ n : ℕ, ∀ A : Finset G, (∀ a ∈ A, ∀ b ∈ A, P.tie x.1 a b → a = b) →
      (∑ a ∈ A, D.Kraw j x a ^ 2) ≤ (n:ℝ)

open scoped Classical in
def K (j : G × Fin d.p) (x : P.X) (a : G) : ℝ :=
  if D.OK j x then D.Kraw j x a else 0

end Coeffs
end HTPair
