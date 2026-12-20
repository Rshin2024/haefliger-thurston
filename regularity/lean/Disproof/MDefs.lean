import Disproof.Defs
import Mathlib.Data.Finsupp.Basic

noncomputable section
namespace HTNegative.M
open Equiv Metric Filter
open scoped Topology ContDiff

abbrev Two := (D × D) →₀ ℤ
def edge (a b : D) : Two := Finsupp.single (a,b) 1
def bd (a b d : D) : Two :=
  edge b d - edge (a*b) d + edge a (b*d) - edge a b
def torus (f g : D) : Two := edge f g - edge g f

def Bounds (f g : D) : Prop :=
  ∃ (k : ℕ) (C : ℝ) (a b d : Fin k → D) (w : Fin k → ℤ),
    (∀ i, ctrl C (a i) ∧ ctrl C (b i) ∧ ctrl C (d i)) ∧
    torus f g = ∑ i, w i • bd (a i) (b i) (d i)

def Conclusion : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ f g : D, Critical.Small 2 1 δ f ∧ Critical.Small 2 1 δ g ∧
    (∀ x, f x = x ∨ g x = x) ∧ ¬ Bounds f g

def Shape (k : ℕ) (w : Fin k → ℤ) (m C : ℕ) (f g : D) : Prop :=
  ∃ (a b d : Fin k → D),
    (∀ i, ctrl C (a i) ∧ ctrl C (b i) ∧ ctrl C (d i)) ∧
    (m:ℤ) • torus f g = ∑ i, w i • bd (a i) (b i) (d i)

def Torsion (f g : D) : Prop :=
  ∃ (k : ℕ) (w : Fin k → ℤ) (m C : ℕ), 0 < m ∧ Shape k w m C f g

def Strong : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ f g : D, Critical.Small 2 1 δ f ∧ Critical.Small 2 1 δ g ∧
    (∀ x, f x = x ∨ g x = x) ∧ ¬ Torsion f g

end HTNegative.M
