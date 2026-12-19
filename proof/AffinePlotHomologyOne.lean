import AffinePlotOne
import AffinePlotCompare

/-!
# Vanishing of first integral simplicial homology
-/

noncomputable section
namespace HaefligerThurston.AffinePlot
open CategoryTheory Limits

/-- This degree does not require dimension at least two. -/
theorem homology_one (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] :
    IsZero ((simplicial E).homology (ModuleCat.of ℤ ℤ) 1) := by
  apply HomologicalComplex.ExactAt.isZero_homology
  rw [HomologicalComplex.exactAt_iff' _ 2 1 0
    (ComplexShape.prev_eq' _ rfl) (ComplexShape.next_eq' _ rfl),ShortComplex.moduleCat_exact_iff]
  intro x _
  change ∃ y, (complex E).d 2 1 y = x
  obtain ⟨v,rfl⟩ := (compare E 1).surjective x
  obtain ⟨w,rfl⟩ := degree_one v
  exact ⟨compare E 2 w,compare_d₂ w⟩

end HaefligerThurston.AffinePlot
