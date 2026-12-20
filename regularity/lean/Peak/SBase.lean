import Peak.Base
import Mathlib.MeasureTheory.Constructions.HaarToSphere

noncomputable section
namespace Peak
open Metric MeasureTheory

abbrev SDir (d : Shape) := ↥(sphere (0:E d) 1)
abbrev sMeasure (d : Shape) : Measure (SDir d) := (volume : Measure (E d)).toSphere
def sAvg {d : Shape} (f : SDir d → ℝ) : ℝ :=
  (∫ x, f x ∂sMeasure d) / (sMeasure d).real Set.univ

lemma sDir_unit {d : Shape} (x : SDir d) : ‖x.val‖ = 1 := mem_sphere_zero_iff_norm.mp x.property

def sCap {d : Shape} (τ : ℝ) (z x : SDir d) : ℝ :=
  max 0 (min 1 (2 - |inner ℝ x.val z.val| / τ))

def sPower {d : Shape} (A : Matrix d) (θ : E d) : ℝ := ‖dual (trans A θ)‖ ^ d.n

end Peak
