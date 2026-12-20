import FiniteDirect.Order
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! # Compactly supported parallel transport with joint finite regularity -/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteTransport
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
  smooth : ∀ (a b : Δ k) (x : E n), ∃ V ∈ 𝓝 (a.val,b.val,x),
    ∃ G : Parameters k × Parameters k × E n → E n,
      ContDiffOn ℝ FiniteDirect.order G V ∧
      ∀ (s t : Δ k) y, (s.val,t.val,y) ∈ V → G (s.val,t.val,y) = T s t y

end FiniteTransport
