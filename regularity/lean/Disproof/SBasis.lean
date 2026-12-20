import Disproof.Defs

noncomputable section
namespace HTNegative
open Equiv Metric MeasureTheory Filter
open scoped Topology ContDiff

/-- A value and its two first partial derivatives. -/
def sj (g : D) (x : E) : Option (Fin 2) → E
  | none => g x
  | some i => fderiv ℝ (g : E → E) x (basis i)

end HTNegative
