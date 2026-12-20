import Orbit.Base
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Scalar profiles for the rank-one displacement in a colored cell. -/
noncomputable section
namespace HTOrbit.F
variable {d : Shape}

def oscill (θ : E d) (ρ p : ℝ) (x : E d) : ℝ :=
  Real.cos (ρ * inner ℝ θ x + p)

def phase (m : ℕ) (p : ℝ) : ℝ := p - (m:ℝ) * (Real.pi / 2)

def atom (a : ℝ) (b : Scalar d) (θ : E d) (ρ p : ℝ) (x : E d) : ℝ :=
  (a / ρ^(d.d+1)) * (b x * oscill θ ρ (phase (d.d+1) p) x)

end HTOrbit.F

