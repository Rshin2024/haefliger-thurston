import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# The integral filling problem for smooth parallel transport

This statement file imports only mathlib. The proof is in
TransportExact.lean. All sums are finite. The dimension n is the
dimension of the Euclidean fiber. The letter k denotes simplex degree.
-/
noncomputable section
namespace SmoothTransport
open scoped ContDiff Topology
open Finsupp

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Parameters (k : ℕ) := Fin (k+1) → ℝ
abbrev Δ (k : ℕ) := ↥(stdSimplex ℝ (Fin (k+1)))

/-- T a b sends an initial value over a to its value over b. -/
abbrev Data (n k : ℕ) := Δ k → Δ k → E n → E n

variable {n k : ℕ}

structure Valid (T : Data n k) : Prop where
  identity : ∀ a x, T a a x = x
  composition : ∀ a b c x, T b c (T a b x) = T a c x
  support : ∃ R : ℝ, ∀ a b x, R < ‖x‖ → T a b x = x
  smooth : ∀ (a b : Δ k) (x : E n), ∃ U ∈ 𝓝 (b.val,x), ∃ f : Parameters k × E n → E n,
    ContDiffOn ℝ ∞ f U ∧ ∀ (t : Δ k) y, (t.val,y) ∈ U → f (t.val,y) = T a t y

/-- Omit vertex i, restricting both endpoints by the same affine map. -/
def face (i : Fin (k+2)) (T : Data n (k+1)) : Data n k :=
  fun a b => T (stdSimplex.map i.succAbove a) (stdSimplex.map i.succAbove b)

abbrev Chain (n k : ℕ) := Data n k →₀ ℤ

def boundary (k : ℕ) : Chain n (k+1) →ₗ[ℤ] Chain n k :=
  linearCombination ℤ fun T => ∑ i : Fin (k+2), (-1:ℤ)^i.val • single (face i T) (1:ℤ)

def Smooth (z : Chain n k) : Prop := ∀ T ∈ z.support, Valid T

/-- Exactness in every positive degree at most the fiber dimension. -/
def Statement : Prop :=
  ∀ n k : ℕ, k+1 ≤ n → ∀ z : Chain n (k+1),
    Smooth z → boundary k z = 0 →
    ∃ b : Chain n (k+2), Smooth b ∧ boundary (k+1) b = z

end SmoothTransport
