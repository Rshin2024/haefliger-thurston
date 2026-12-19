import PathsAuditSSet
import SmoothPlotVanishing

/-!
# Integral homology of the literal compact smooth family quotient

The first proof uses the equivalence of simplicial sets. The second
passes through unnormalized integral cycles and the degreewise
inclusion into the ambient direct sum. At degree zero the unreduced
Mathlib homology is nonzero, as a check on indexing and coefficients.
-/

noncomputable section
namespace HaefligerThurston.Paths.Audit
open Rapid AffinePlot Set Filter Topology
open scoped Classical ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n m : ℕ} {f : Point n → Diff E} {r : ℝ}
open CategoryTheory Limits
open Placement.Linear (ordinary)
open Placement.Linear.Model (reduced_exact)
open AffinePlot.Stairs (differential differential_atom compare_differential)

theorem literal_homology (d k : ℕ) (h : 0<k) (e : k≤d) :
    IsZero ((orbitSpace (EuclideanSpace ℝ (Fin d))).homology (ModuleCat.of ℤ ℤ) k) :=
  IsZero.of_iso (plot_vanishing d k h e)
    ((SSet.homologyFunctor (ModuleCat.of ℤ ℤ) k).mapIso (normalizedIso _))

theorem unnormalized (d k : ℕ) (e : k+1≤d)
    (v : AffinePlot.Chain (EuclideanSpace ℝ (Fin d)) (k+1)) (h : differential k v=0) :
    ∃ u : AffinePlot.Chain (EuclideanSpace ℝ (Fin d)) (k+2), differential (k+1) u=v := by
  let E := EuclideanSpace ℝ (Fin d)
  have dim : k+1≤Module.finrank ℝ E := by
    rw [finrank_euclideanSpace,Fintype.card_fin];exact e
  exact reduced_exact (Finish.ordinary_all E (k+1) (Nat.succ_pos _) dim) v h

lemma first_zero (v : AffinePlot.Chain E 1) : differential 0 v=0 := by
  apply AffinePlot.on_support (differential 0) 0 v
  intro x _
  rw [show Finsupp.single x (1:ℤ)=atom x from rfl,differential_atom,Fin.sum_univ_two]
  rw [only_vertex (x.face 0) (x.face 1)]
  norm_num

theorem nonzero_zero (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ¬IsZero ((AffinePlot.simplicial E).homology (ModuleCat.of ℤ ℤ) 0) := by
  intro h
  change IsZero ((AffinePlot.complex E).homology 0) at h
  rw [←HomologicalComplex.exactAt_iff_isZero_homology,
    HomologicalComplex.exactAt_iff' _ 1 0 0 (ComplexShape.prev_eq' _ rfl)
      ChainComplex.next_nat_zero, ShortComplex.moduleCat_exact_iff] at h
  let z := atom (Plot.constant : Plot E 0)
  have q : (AffinePlot.complex E).d 0 0 (compare E 0 z) = 0 := by
    rw [(AffinePlot.complex E).shape _ _ (by simp)];rfl
  obtain ⟨u,hu⟩ := h _ q
  change (AffinePlot.complex E).d 1 0 u=compare E 0 z at hu
  obtain ⟨w,rfl⟩ := (compare E 1).surjective u
  rw [compare_differential,first_zero] at hu
  exact one_ne_zero (Finsupp.single_eq_zero.mp ((compare E 0).injective hu.symm))

end HaefligerThurston.Paths.Audit
