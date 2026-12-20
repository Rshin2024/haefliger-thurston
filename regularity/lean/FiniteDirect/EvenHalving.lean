import FiniteDirect.EvenGrid
import FiniteDirect.EvenChunks
import FiniteDirect.EvenScale
import FiniteDirect.EvenDisjoint
import FiniteDirect.EvenHalves
import FiniteDirect.EvenNumbers
import FiniteDirect.JointOne

/-!
# Unconditional halving when the differentiability order is at most the dimension

A finite subdivision supplies the inputs for disjoint affine contractions.
The worst jet amplification is absorbed by the number of disjoint slots.
-/
noncomputable section
namespace HTFamily.G
open Critical Metric
namespace Packing

theorem halves (n r : ℕ) (hr : 1 ≤ r) (hn : r ≤ n) : Halves (E n) r := by
  obtain ⟨M,hM,ha,ha1,hstep⟩ := choose_count n r hr hn
  obtain ⟨z,T,hT,hc,hb,hd⟩ := grid n M (hr.trans hn) hM
  obtain ⟨δ,hδ,cut⟩ := chunks n r (M^n) hr (pow_pos hM n)
  apply halves_of_moves (List.finRange (M^n)) T hT hδ
  intro ε he het f hf
  obtain ⟨g,hg,ef⟩ := cut ε he het f hf
  have data := fun i => scale hr ha ha1 (hT i) (hc i) ((hg i).mono le_rfl (hstep ε he))
  let U := fun i => T i '' closedBall (0:E n) 1
  have closed (i) : IsClosed (U i) :=
    ((isCompact_closedBall (0:E n) 1).image (hT i).regular.continuous).isClosed
  have hsmall : step r (M^n) ε ≤ ε :=
    (hstep ε he).trans ((mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ ha.le ha1)).trans (by linarith))
  refine ⟨g,ef,fun i => ⟨(hg i).mono (by norm_num) hsmall,
    (data i).1.mono le_rfl (by linarith)⟩,?_⟩
  exact disjoint_prod _ (List.nodup_finRange (M^n)) (Word.moved T g) U closed hb hd
    (fun i => (data i).2) (by positivity) (fun i => (data i).1)

theorem fixed_general (n r : ℕ) (hr : 1 ≤ r) (hn : r ≤ n) : FixedLocal (E n) r := by
  let _ : NeZero n := ⟨(show 0 < n from hr.trans hn).ne'⟩
  exact (halves n r hr hn).fixedLocal hr

end Packing

theorem fixed (d : ℕ) [NeZero d] : FixedLocal (EuclideanSpace ℝ (Fin (2*d))) (d+1) := by
  have hd := NeZero.pos d
  exact Packing.fixed_general _ _ (by omega) (by omega)

theorem first (d : ℕ) [NeZero d] :
    CategoryTheory.Limits.IsZero
      ((@FiniteTransport.simplicial ⟨d⟩ (2*d)).homology (ModuleCat.of ℤ ℤ) 1) := by
  let _ : FiniteDirect.Regularity := ⟨d⟩
  exact FiniteTransport.homology_one (n := 2*d) (fixed d)

#print axioms Packing.fixed_general
#print axioms first
end HTFamily.G
