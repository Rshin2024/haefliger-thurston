import FinishInduction
import FirstObstruction

/-!
# Integral homology of compactly supported smooth diffeomorphism plots

The simplicial set is defined in AffinePlotModel. Its degree k
simplices are smooth families on the closed k-simplex with one
common compact support bound, modulo constant right translation.
Smoothness means a joint smooth extension across all faces. The
representative has value the identity at the last vertex.

The results below use mathlib's simplicial homology with integral
coefficients. No topological comparison with the Haefliger fiber is
assumed here. That comparison is a separate geometric argument.
-/
noncomputable section
namespace HaefligerThurston
open CategoryTheory Limits Module

theorem smooth_plot_homology
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (k : ℕ) (hk : 0 < k) (h : k ≤ finrank ℝ E) :
    IsZero ((AffinePlot.simplicial E).homology (ModuleCat.of ℤ ℤ) k) := by
  cases k with
  | zero => exact False.elim ((lt_irrefl 0) hk)
  | succ k =>
    exact (Placement.Linear.ordinary_iff E k).mpr (Finish.ordinary_all E (k+1) hk h)

theorem plot_vanishing (n k : ℕ) (hk : 0 < k) (hkn : k ≤ n) :
    IsZero ((PlotSpace n).homology (ModuleCat.of ℤ ℤ) k) :=
  smooth_plot_homology (EuclideanSpace ℝ (Fin n)) k hk
    (by rw [finrank_euclideanSpace,Fintype.card_fin];exact hkn)

theorem family_vanishing {I : Type} (a : ThinArray.Weight I)
    (D P : Type) [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [Nontrivial D]
    (k : ℕ) (hk : 0 < k) (h : k ≤ finrank ℝ (D × P)) :
    IsZero ((ThinArray.simultaneous a D P).homology (ModuleCat.of ℤ ℤ) k) := by
  cases k with
  | zero => exact False.elim ((lt_irrefl 0) hk)
  | succ k => exact (Placement.Linear.family_iff a D P k).mpr ((Finish.through k).2 D P h a)

end HaefligerThurston
