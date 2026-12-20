import FiniteCritical.HalfStep
import FiniteCritical.SpectralBISG
import FiniteCritical.Launch
import FiniteCritical.Extend

/-! # Local perfectness from the projective restricted spectral gap -/
noncomputable section
namespace Critical
open MeasureTheory Spectral

variable (I : Type) [Fintype I] [Nonempty I] {r : ℕ}

theorem local_of_gap (hr : 1 ≤ r)
    (hgap : BISGInput (MatGroup.representation (volume : Measure (EuclideanSpace ℝ I)))) :
    FixedLocal (EuclideanSpace ℝ I) r :=
  fixed_after_analysis hr (Launch.start I hr hgap)
    (Extend.prepared volume hr) (expansion_of_chart (MatGroup.affineChart volume) hgap r)

theorem local_of_complex_gap (hr : 1 ≤ r)
    (hgap : MatGroup.ComplexGap (volume : Measure (EuclideanSpace ℝ I))) :
    FixedLocal (EuclideanSpace ℝ I) r :=
  local_of_gap I hr (MatGroup.gap_of_complex volume hgap)

/-- Full local fixed-first assertion, using only the stated projective
special linear restricted-gap premise. -/
theorem local_of_corollaryC (hr : 1 ≤ r)
    (h : MatGroup.CorollaryC (volume : Measure (EuclideanSpace ℝ I))) :
    FixedLocal (EuclideanSpace ℝ I) r :=
  local_of_gap I hr (MatGroup.real_gap volume h)

end Critical

