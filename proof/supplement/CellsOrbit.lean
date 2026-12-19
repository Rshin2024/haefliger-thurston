import CellsBasic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Instances.Matrix

/-! A disk of parameters, with an extra factor P, maps onto Q.
The only identifications are on the boundary, with image there
inside a copy of P. -/
noncomputable section
namespace HaefligerThurston.Cells
open scoped unitInterval Topology
open Metric


abbrev SO (n : ℕ) := ↥(Matrix.specialOrthogonalGroup (Fin n) ℝ)
abbrev Column (n : ℕ) := Fin n → ℝ
def pole (n : ℕ) : Column (n+1) := Pi.single 0 1

def column {n : ℕ} (A : SO (n+1)) : Column (n+1) := fun i => A.val i 0

def UnitCol {n : ℕ} (v : Column n) : Prop := ∑ i, v i ^ 2 = 1

structure Attachment (n : ℕ) (P Q : Type) [TopologicalSpace P] [TopologicalSpace Q] where
  chart : C(Cell n × P,Q)
  onto : Function.Surjective chart
  same : ∀ u v, chart u = chart v → u = v ∨ (‖u.1.val‖ = 1 ∧ ‖v.1.val‖ = 1)
  base : C(P,Q)
  inj : Function.Injective base
  side : ∀ u : Cell n × P, ‖u.1.val‖ = 1 → chart u ∈ Set.range base

end HaefligerThurston.Cells
