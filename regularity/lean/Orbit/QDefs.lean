import Orbit.Profile
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Reciprocal height for a measure-preserving extension. -/
noncomputable section
namespace HTOrbit
open MeasureTheory Set
open scoped ENNReal
variable {d : Shape} {G : Type} [Group G] {F : Fin d.p → G} {flatG : G → Prop}

def exponent (d : Shape) : ℝ := -((d.d:ℝ) / (d.n:ℝ))

def height (d : Shape) (t : ℝ) : ℝ := t ^ exponent d

namespace Profile
variable (P : Profile d G F flatG)

abbrev X := P.Y × ℝ

def measure : Measure P.X := P.μ.prod (volume.restrict (Ioi (0:ℝ)))

def lift (g : G) (z : P.X) : P.X := (P.T g z.1, z.2 / (P.A g z.1).det)

def K (j : G × Fin d.p × Ind d) (z : P.X) (a : G) : ℝ :=
  height d z.2 * P.V j.1 j.2.1 z.1 a j.2.2

def coeff (z : P.X) := height d z.2 * P.b z.1

def region (c : ℝ) : Set P.X := {z | c ≤ P.coeff z} ∩ {z | z.2 ∈ Icc (1:ℝ) 2}

end Profile
end HTOrbit
