import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Common coordinates and conventions for the elementary local estimate. -/
noncomputable section
namespace Gap
open MeasureTheory

@[ext] structure Mat (R : Type) where
  a : R
  b : R
  c : R
  d : R
deriving DecidableEq

namespace Mat
variable {R : Type}

instance [Zero R] [One R] : One (Mat R) := ⟨⟨1,0,0,1⟩⟩
instance [Add R] [Mul R] : Mul (Mat R) := ⟨fun X Y =>
  ⟨X.a*Y.a + X.b*Y.c, X.a*Y.b + X.b*Y.d,
    X.c*Y.a + X.d*Y.c, X.c*Y.b + X.d*Y.d⟩⟩

def det [Mul R] [Sub R] (X : Mat R) := X.a*X.d - X.b*X.c
def tr [Add R] (X : Mat R) := X.a + X.d
def adj [Neg R] (X : Mat R) : Mat R := ⟨X.d,-X.b,-X.c,X.a⟩
def scale [Mul R] (t : R) (X : Mat R) : Mat R := ⟨t*X.a,t*X.b,t*X.c,t*X.d⟩
def normalize (X : Mat ℤ) (D : ℝ) : Mat ℝ :=
  ⟨X.a/D, X.b/D, X.c/D, X.d/D⟩

def Bound (X : Mat ℝ) (H : ℝ) : Prop :=
  |X.a| ≤ H ∧ |X.b| ≤ H ∧ |X.c| ≤ H ∧ |X.d| ≤ H

def Near (X : Mat ℝ) (δ : ℝ) : Prop :=
  |X.a-1| ≤ δ ∧ |X.b| ≤ δ ∧ |X.c| ≤ δ ∧ |X.d-1| ≤ δ

def den (X : Mat ℝ) (x : ℝ) := X.c*x + X.d
def mob (X : Mat ℝ) (x : ℝ) := (X.a*x + X.b) / X.den x
def delta (X : Mat ℝ) := X.tr^2 - 4

end Mat

abbrev H := Lp ℝ 2 (volume : Measure ℝ)
abbrev Op := H →L[ℝ] H

def avg {I : Type} [Fintype I] (f : I → ℝ) : ℝ :=
  (∑ i, f i) / (Fintype.card I:ℝ)

def cut (x : ℝ) := max 0 (min 1 (5 - |x|))

def haar (N u x : ℝ) : ℝ :=
  if u ≤ x ∧ x < u + 1/(2*N) then Real.sqrt N else
    if u + 1/(2*N) ≤ x ∧ x < u + 1/N then -Real.sqrt N else 0

end Gap
