import Family.Base
import Mathlib.Data.Finsupp.Basic

noncomputable section
namespace HTFamily.M
open Equiv Metric Filter
open scoped Topology ContDiff

abbrev Two (d : ℕ) := (D d × D d) →₀ ℤ

variable {d : ℕ}

def edge (a b : D d) : Two d := Finsupp.single (a,b) 1
def bd (a b c : D d) : Two d :=
  edge b c - edge (a*b) c + edge a (b*c) - edge a b
def torus (f g : D d) : Two d := edge f g - edge g f

def Bounds (f g : D d) : Prop :=
  ∃ (k : ℕ) (C : ℝ) (a b c : Fin k → D d) (w : Fin k → ℤ),
    (∀ i, ctrl C (a i) ∧ ctrl C (b i) ∧ ctrl C (c i)) ∧
    torus f g = ∑ i, w i • bd (a i) (b i) (c i)

def Conclusion (d : ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ f g : D d, Critical.Small (d+1) 1 δ f ∧ Critical.Small (d+1) 1 δ g ∧
    (∀ x, f x = x ∨ g x = x) ∧ ¬ Bounds f g

def Shape (k : ℕ) (w : Fin k → ℤ) (m C : ℕ) (f g : D d) : Prop :=
  ∃ (a b c : Fin k → D d),
    (∀ i, ctrl C (a i) ∧ ctrl C (b i) ∧ ctrl C (c i)) ∧
    (m:ℤ) • torus f g = ∑ i, w i • bd (a i) (b i) (c i)

def Torsion (f g : D d) : Prop :=
  ∃ (k : ℕ) (w : Fin k → ℤ) (m C : ℕ), 0 < m ∧ Shape k w m C f g

def Strong (d : ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ f g : D d, Critical.Small (d+1) 1 δ f ∧ Critical.Small (d+1) 1 δ g ∧
    (∀ x, f x = x ∨ g x = x) ∧ ¬ Torsion f g

end HTFamily.M

