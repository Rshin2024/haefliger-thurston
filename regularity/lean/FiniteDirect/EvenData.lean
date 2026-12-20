import FiniteCritical.Control
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Euclidean supports and numerical parameters for disjoint packing. -/
noncomputable section
namespace HTFamily.G.Packing

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev D (n : ℕ) := Equiv.Perm (E n)

def ratio (n M : ℕ) : ℝ := 1 / (8 * (n : ℝ) * M)
def cost (r : ℕ) : ℝ := (r.factorial : ℝ) * (1+1)^r
def step (r N : ℕ) (ε : ℝ) : ℝ := cost r * ((1 / (N : ℝ)) * ε)

end HTFamily.G.Packing
