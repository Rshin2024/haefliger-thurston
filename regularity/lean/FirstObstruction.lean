import AffinePlotHomology
import AffinePlotHomologyOne

/-!
# Vanishing through degree two for compactly supported smooth plots

PlotSpace n assigns to each degree the smooth families of compactly
supported diffeomorphisms of Euclidean n-space on the standard simplex,
modulo constant right translation. A simplex is represented by its
unique normalization at the last vertex. See AffinePlotModel for the
identification of this normalization with the quotient.

These are simplicial homology statements in mathlib. The separate
geometric comparison uses Mather–Thurston and the Hurewicz theorem.
-/
noncomputable section
namespace HaefligerThurston
open CategoryTheory Limits

abbrev PlotSpace (n : ℕ) := AffinePlot.simplicial (EuclideanSpace ℝ (Fin n))

theorem plot_H1 (n : ℕ) :
    IsZero ((PlotSpace n).homology (ModuleCat.of ℤ ℤ) 1) :=
  AffinePlot.homology_one _

theorem plot_H2 (n : ℕ) (hn : 2 ≤ n) :
    IsZero ((PlotSpace n).homology (ModuleCat.of ℤ ℤ) 2) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 2 d]
  exact AffinePlot.homology_two d

theorem first_obstruction (n : ℕ) (hn : 2 ≤ n) :
    ∀ k : ℕ, 1 ≤ k → k ≤ 2 →
      IsZero ((PlotSpace n).homology (ModuleCat.of ℤ ℤ) k) := by
  intro k a b
  rcases (show k = 1 ∨ k = 2 by omega) with rfl|rfl
  · exact plot_H1 _
  · exact plot_H2 _ hn

end HaefligerThurston
