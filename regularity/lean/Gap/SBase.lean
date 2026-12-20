import Gap.Targets

/-! # Scalar Haar trace notation -/
noncomputable section
namespace Gap.S
open MeasureTheory

def quad (A : Mat ℝ) (x : ℝ) : ℝ := -A.c*x^2 + (A.a-A.d)*x + A.b
def slope (A : Mat ℝ) (r : ℝ) : ℝ := (A.a-A.d-2*A.c*r) / A.den r
def tangent (A : Mat ℝ) (r x : ℝ) : ℝ := x + slope A r * (x-r)

def region (A : Mat ℝ) (N X : ℝ) : Set ℝ :=
  {x | |x| ≤ 6 ∧ |quad A x| ≤ 7*X/N}

def ker (N : ℝ) (A : Mat ℝ) (x u : ℝ) : ℝ :=
  cut u * (|A.den x|⁻¹ * haar N u (A.mob x) * haar N u x)

def lin (N : ℝ) (A : Mat ℝ) (r x u : ℝ) : ℝ :=
  cut r * (|A.den r|⁻¹ * haar N u (tangent A r x) * haar N u x)

def traceAt (N : ℝ) (A : Mat ℝ) (x : ℝ) : ℝ := ∫ u, ker N A x u
def linAt (N : ℝ) (A : Mat ℝ) (r x : ℝ) : ℝ := ∫ u, lin N A r x u

structure Params (N X R : ℝ) : Prop where
  x : 1 ≤ X
  n : 1 ≤ N
  r : 0 < R
  width : 1 ≤ N * R
  tiny : 16 * X^2 * R ≤ 1
  thin : N * R^2 ≤ 1

structure Root (A : Mat ℝ) (N R r : ℝ) : Prop where
  bd : |r| ≤ 7
  eq : quad A r = 0
  slope_large : 1 ≤ |slope A r| * (N * R)

end Gap.S
