import FiniteCritical.LoopShift
import Mathlib.Analysis.Convex.StdSimplex

/-! Standard closed simplex and its face maps for the connectivity argument. -/
noncomputable section
namespace FiniteOrderTools.Hur
open scoped unitInterval Topology

abbrev S (k : ℕ) := stdSimplex ℝ (Fin (k+1))
abbrev B (k : ℕ) := Fin k → I
def Rim {k : ℕ} (t : S k) : Prop := ∃ i, t.val i = 0
def Based {k : ℕ} {Y : Type} [TopologicalSpace Y] (y : Y) (f : C(S k,Y)) : Prop :=
  ∀ t, Rim t → f t = y

def insert {k : ℕ} (i : Fin (k+2)) : C(S k,S (k+1)) :=
  ⟨stdSimplex.map i.succAbove, stdSimplex.continuous_map _⟩

def face {k : ℕ} {Y : Type} [TopologicalSpace Y] (i : Fin (k+2))
    (f : C(S (k+1),Y)) : C(S k,Y) := f.comp (insert i)

end FiniteOrderTools.Hur
