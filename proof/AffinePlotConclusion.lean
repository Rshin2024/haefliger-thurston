import AffinePlotStraighten
import CloseFill

/-!
# Integral vanishing in degree two for smooth compactly supported plots

The parameter dim gives the Euclidean dimension dim+2. The groups are
the full compactly supported smooth diffeomorphism groups, the simplex
model takes the quotient by constant right translation, and chains are
unnormalized with integral coefficients.
-/

noncomputable section
namespace HaefligerThurston.AffinePlot

/-- Every integral smooth plot two-cycle is the boundary of a finite
integral sum of smooth three-simplices, in each Euclidean dimension ≥ 2. -/
theorem degree_two (dim : ℕ) :
    (d₂ (E := DimSpace dim)).ker = (d₃ (E := DimSpace dim)).range :=
  exact_of_local (fun b => CloseBar.fill dim b (by norm_num : (0:ℝ) < 1/100))

theorem fills (dim : ℕ) (v : Chain (DimSpace dim) 2) (hv : d₂ v = 0) :
    ∃ w : Chain (DimSpace dim) 3, d₃ w = v := by
  have h : v ∈ (d₂ (E := DimSpace dim)).ker := hv
  rw [degree_two] at h
  exact h

end HaefligerThurston.AffinePlot
