import Pair.RDirection
import Pair.RProduct
import Pair.RTheory

/-! The selected signal is measured one coordinate at a time, using
the sampled unit covector in each tensor slot. -/
noncomputable section
namespace HTPair.R
open MeasureTheory

variable {d : Shape} {G Y : Type} [Group G] [TopologicalSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] {μ : Measure Y} [IsFiniteMeasure μ]
    {w : World d G Y μ} {a : G →* Maps d}

def model (T : Theory w.prod a) (i : Fin d.p) : Probe d :=
  fun m x j => T.U i 1 (direction d Y j) m x

end HTPair.R
