import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Finsupp.SMul

/-!
# The higher bar statement using only Mathlib

The parameters are actual differentiability, spatial dimension and
homological degree. The identity holds in ordinary finite integral chains.
-/
noncomputable section
namespace PeakTorus
open Equiv

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Map (n : ℕ) := Equiv.Perm (Space n)
abbrev Branch := ℕ → Bool

variable {n p : ℕ}

def Diffeo (r : ℕ) (f : Map n) : Prop :=
  ContDiff ℝ r (f : Space n → Space n) ∧ ContDiff ℝ r (f.symm : Space n → Space n) ∧
  ∃ R : ℝ, ∀ x : Space n, R < ‖x‖ → f x = x

def Small (r : ℕ) (δ : ℝ) (f : Map n) : Prop :=
  Diffeo r f ∧ (∀ x : Space n, 1 < ‖x‖ → f x = x) ∧
  ∀ j : ℕ, j ≤ r → ∀ x, ‖iteratedFDeriv ℝ j ((f : Space n → Space n) - id) x‖ < δ

abbrev Chains (n p : ℕ) := (Fin p → Map n) →₀ ℤ

def face (i : Fin (p+2)) (a : Fin (p+1) → Map n) (j : Fin p) : Map n :=
  if i.val ≤ j.val then a j.succ else
    if i.val = j.val+1 then a j.castSucc * a j.succ else a j.castSucc

def boundary (a : Fin (p+1) → Map n) : Chains n p :=
  ∑ i : Fin (p+2), (-1:ℤ)^i.val • Finsupp.single (face i a) 1

def torus (a : Fin p → Map n) : Chains n p :=
  ∑ σ : Perm (Fin p), (Perm.sign σ : ℤ) • Finsupp.single (a ∘ σ) 1

def Cycle : ∀ {p : ℕ}, (Fin p → Map n) → Prop
  | 0, _ => True
  | p+1, a => ∑ σ : Perm (Fin (p+1)), (Perm.sign σ : ℤ) • boundary (a ∘ σ) = 0

/-- Continuum many arbitrarily small commuting tori are independent,
even allowing all compact supports for the letters in the filling. -/
def Statement : Prop :=
  ∀ r n p : ℕ, 2 ≤ r → 2*(r-1) ≤ n → n ≤ p*(r-1) →
    ∀ δ : ℝ, 0 < δ → ∃ F : Branch → Fin p → Map n,
    (∀ b i, Small r δ (F b i) ∧ Small r δ (F b i)⁻¹) ∧
    (∀ b i j, i ≠ j → ∀ x, F b i x = x ∨ F b j x = x) ∧
    (∀ b i j, F b i * F b j = F b j * F b i) ∧
    (∀ b, Cycle (F b)) ∧
    ∀ l : ℕ, ∀ t : Fin l → Branch, Function.Injective t →
      ∀ z : Fin l → ℤ, z ≠ 0 → ∀ k : ℕ, ∀ w : Fin k → ℤ,
      ∀ a : Fin k → Fin (p+1) → Map n, (∀ j i, Diffeo r (a j i)) →
      (∑ j, z j • torus (F (t j))) ≠ ∑ j, w j • boundary (a j)

end PeakTorus
