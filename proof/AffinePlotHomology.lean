import AffinePlotConclusion
import AffinePlotCompare

/-!
# The second integral simplicial homology of compact smooth plots
-/

noncomputable section
namespace HaefligerThurston.AffinePlot
open CategoryTheory.Limits

/-- The quotient simplicial set of smooth uniformly compact plots of the
Euclidean diffeomorphism group has vanishing second integral homology,
using Mathlib's `SSet.homology` with coefficients in ℤ. -/
theorem homology_two (dim : ℕ) :
    IsZero ((simplicial (DimSpace dim)).homology (ModuleCat.of ℤ ℤ) 2) :=
  isZero_homology_of_exact (degree_two dim)

end HaefligerThurston.AffinePlot
