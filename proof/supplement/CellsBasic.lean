import Mathlib.Topology.CWComplex.Classical.Finite
import Mathlib.Topology.Homotopy.Basic

/-! Closed cells use the maximum norm, as in mathlib's CW complexes. -/
noncomputable section
namespace HaefligerThurston.Cells
open scoped unitInterval Topology
open Metric

abbrev Cell (j : ℕ) := ↥(closedBall (0 : Fin j → ℝ) 1)
abbrev Skin (j : ℕ) := ↥(sphere (0 : Fin j → ℝ) 1)
def inc (j : ℕ) : C(Skin j,Cell j) :=
  ⟨fun t => ⟨t.val,sphere_subset_closedBall t.property⟩,
    continuous_subtype_val.subtype_mk _⟩

def Fills {E B : Type} [TopologicalSpace E] [TopologicalSpace B]
    (p : E → B) (d : ℕ) : Prop :=
  ∀ j ≤ d, ∀ (b : C(Cell j,B)) (a : C(Skin j,E)),
    (∀ t, p (a t) = b (inc j t)) →
      ∃ h : C(Cell j,E), (∀ t, h (inc j t) = a t) ∧ ∀ u, p (h u) = b u

def endpoints {Y : Type} [TopologicalSpace Y] (p : C(I,Y)) : Y × Y := (p 0,p 1)

end HaefligerThurston.Cells
