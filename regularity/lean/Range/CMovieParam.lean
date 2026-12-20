import Range.CData
import FiniteDirect.FoldGraph

/-! The two affine parameters of a marked simplex and their face identities. -/

noncomputable section
namespace HTRange.C

open FiniteTransport FiniteOrderTools Strip
open FiniteTransport.Box.Fold (Mark clock bit constant clock_comp clock_true clock_false)
open scoped unitInterval

variable {n k m j : ℕ}

/-- The original parameter and the interval parameter on a prism simplex. -/
def movieParam (v : Mark m k) (s : Δ m) : Δ k × I :=
  (stdSimplex.map (Prod.fst ∘ v) s, clock v s)

theorem movieParam_continuous (v : Mark m k) : Continuous (movieParam v) := by
  have h : Continuous (clock v) := by
    apply Continuous.subtype_mk
    exact (continuous_apply 0).comp
      (continuous_subtype_val.comp (stdSimplex.continuous_map (bit v)))
  exact (stdSimplex.continuous_map (Prod.fst ∘ v)).prodMk h

theorem movieParam_comp (v : Mark m k) (w : V j → V m) (s : Δ j) :
    movieParam v (stdSimplex.map w s) = movieParam (v ∘ w) s := by
  rw [movieParam, stdSimplex.map_comp_apply, clock_comp]
  rfl

theorem movieParam_side (i : Fin (k+2)) (v : Mark m k) (s : Δ m) :
    movieParam (sideMap i ∘ v) s =
      (stdSimplex.map i.succAbove (movieParam v s).1, (movieParam v s).2) := by
  change (stdSimplex.map (i.succAbove ∘ (Prod.fst ∘ v)) s, clock v s) =
    (stdSimplex.map i.succAbove (stdSimplex.map (Prod.fst ∘ v) s), clock v s)
  rw [stdSimplex.map_comp_apply]

theorem movieParam_false (s : Δ k) : movieParam (constant k false) s = (s,0) := by
  change (stdSimplex.map id s, clock (constant k false) s) = _
  rw [stdSimplex.map_id_apply, clock_false]

theorem movieParam_true (s : Δ k) : movieParam (constant k true) s = (s,1) := by
  change (stdSimplex.map id s, clock (constant k true) s) = _
  rw [stdSimplex.map_id_apply, clock_true]

/-- Grouping barycentric coordinates along a vertex map preserves evaluation. -/
theorem movie_sum_map (w : V j → V k) (s : Δ j) (F : V k → E n) :
    (∑ i, (stdSimplex.map w s).val i • F i) = ∑ i, s.val i • F (w i) := by
  change (∑ i, FunOnFinite.linearMap ℝ ℝ w s.val i • F i) = _
  simp only [FunOnFinite.linearMap_apply_apply, Finset.sum_smul]
  rw [← Finset.sum_fiberwise Finset.univ w (fun i => s.val i • F (w i))]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro i hi
  rw [(Finset.mem_filter.mp hi).2]

theorem movie_sum_vertex (i : V k) (F : V k → E n) :
    (∑ j, (stdSimplex.vertex (S := ℝ) i).val j • F j) = F i := by
  simp [Pi.single_apply]

end HTRange.C
