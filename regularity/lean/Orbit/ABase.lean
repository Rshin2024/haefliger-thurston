import Orbit.AFlatDefs
import Mathlib.Order.Filter.Ultrafilter.Basic

/-! Scalar and tensor signals with the ultralimit pairing. -/
noncomputable section
namespace HTOrbit.A
open Filter MeasureTheory

variable {d : Shape}

abbrev uf := (hyperfilter ℕ).toFilter

def sdot (u v : Weight d) : ℝ := limUnder uf (fun n => ∫ x, u n x * v n x)

def tdot (U V : Probe d) : ℝ := limUnder uf (test U V 1)

def comp (U : Probe d) (j : Ind d) : Weight d := fun n x => U n x j

def weigh (w : Weight d) (U : Probe d) : Probe d := fun n x => w n x • U n x

end HTOrbit.A
