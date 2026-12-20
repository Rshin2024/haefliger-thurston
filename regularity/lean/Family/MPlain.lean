import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Data.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Finsupp.SMul

/-!
# An integral bar-chain statement in Mathlib's language

The integer differentiability is r and the real dimension is 2(r−1).
Finite sums of triples may have arbitrary compact supports.
-/
noncomputable section
namespace FamilyTorus

abbrev Space (r : ℕ) := EuclideanSpace ℝ (Fin (2*(r-1)))
abbrev Map (r : ℕ) := Equiv.Perm (Space r)
abbrev Branch := ℕ → Bool

variable {r : ℕ}

def Diffeo (f : Map r) : Prop :=
  ContDiff ℝ r (f : Space r → Space r) ∧
  ContDiff ℝ r (f.symm : Space r → Space r) ∧
  ∃ R : ℝ, ∀ x : Space r, R < ‖x‖ → f x = x

def Small (δ : ℝ) (f : Map r) : Prop :=
  Diffeo f ∧ (∀ x : Space r, 1 < ‖x‖ → f x = x) ∧
  ∀ j : ℕ, j ≤ r → ∀ x, ‖iteratedFDeriv ℝ j ((f : Space r → Space r) - id) x‖ < δ

abbrev Two (r : ℕ) := (Map r × Map r) →₀ ℤ
def bar (f g : Map r) : Two r := Finsupp.single (f,g) 1

def boundary (f g h : Map r) : Two r :=
  bar g h - bar (f*g) h + bar f (g*h) - bar f g

/-- A continuum of independent commuting tori with arbitrarily small
forward and inverse displacements, in every integer regularity r ≥ 2. -/
def Statement : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∀ δ : ℝ, 0 < δ → ∃ F G : Branch → Map r,
    (∀ b, Small δ (F b) ∧ Small δ (F b)⁻¹ ∧ Small δ (G b) ∧ Small δ (G b)⁻¹ ∧
      (∀ x, F b x = x ∨ G b x = x) ∧ F b * G b = G b * F b) ∧
    ∀ l : ℕ, ∀ t : Fin l → Branch, Function.Injective t →
      ∀ z : Fin l → ℤ, z ≠ 0 → ∀ k : ℕ, ∀ w : Fin k → ℤ, ∀ a b c : Fin k → Map r,
      (∀ i, Diffeo (a i) ∧ Diffeo (b i) ∧ Diffeo (c i)) →
      (∑ j, z j • (bar (F (t j)) (G (t j)) - bar (G (t j)) (F (t j)))) ≠
        ∑ i, w i • boundary (a i) (b i) (c i)

end FamilyTorus
