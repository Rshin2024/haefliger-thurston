import Family.WSInterface
import Mathlib.MeasureTheory.Constructions.HaarToSphere

noncomputable section
namespace HTFamily
open Metric MeasureTheory
abbrev SDir (d : ℕ) := ↥(sphere (0:E d) 1)
abbrev sMeasure (d : ℕ) : Measure (SDir d) := (volume : Measure (E d)).toSphere
def sAvg {d : ℕ} (f : SDir d → ℝ) : ℝ := (∫ x, f x ∂sMeasure d) / (sMeasure d).real Set.univ

lemma sDir_unit {d : ℕ} (x : SDir d) : ‖x.val‖ = 1 := mem_sphere_zero_iff_norm.mp x.property

def sCap {d : ℕ} (τ : ℝ) (z x : SDir d) : ℝ :=
  max 0 (min 1 (2 - |inner ℝ x.val z.val| / τ))

end HTFamily
