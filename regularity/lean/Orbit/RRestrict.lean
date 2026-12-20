import Orbit.RRestrictCore
import Orbit.RGather

/-! # Countable almost-everywhere coefficient data give a pointwise profile. -/
namespace HTOrbit.R
open MeasureTheory

variable {d : Shape} {G Y : Type} [Group G] [Countable G]
  [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {μ : Measure Y} [IsFiniteMeasure μ] {W : World d G Y μ}
  {F : Fin d.p → G} {flatG : G → Prop}

/-- Select common bounds and integrable witnesses, then restrict every
field and every map to the same invariant set of full measure. -/
theorem RData.profile (R : RData W F flatG) : Nonempty (Profile d G F flatG) := by
  obtain ⟨L, w, C, hL, hw, hC⟩ := R.gather
  exact ⟨R.toProfile C hL hw hC⟩

end HTOrbit.R
