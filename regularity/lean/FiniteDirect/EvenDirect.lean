import FiniteDirect.EvenHalving
import FiniteDirect.DirectAnswer
import FiniteDirect.PlainCompare

/-!
# Unconditional connectivity up to one more than the codimension

The uniform halving argument supplies the required first homology
vanishing in the full range 1 ≤ r ≤ n. In particular this covers
codimension 2d and differentiability order d+1.
-/
noncomputable section
namespace PlainFiniteHaefliger
open FiniteOrderTools FiniteDirect
open scoped Topology

theorem through_succ_le [Regularity] (n : ℕ) (h : order ≤ n) : QuestionAt n := by
  have hn := lt_of_lt_of_le order_pos h
  have F := HTFamily.G.Packing.fixed_general n order order_ge_one h
  exact (questionAt_iff n).mpr (all_frames n hn (FiniteTransport.vanishing_one n hn F))

theorem through_succ_subcritical (n r : ℕ) (hr : 0 < r) (hn : r ≤ n) :
    @QuestionAt ⟨r-1⟩ n :=
  @through_succ_le ⟨r-1⟩ n ((represented_order r hr).trans_le hn)

theorem even_through_succ (d : ℕ) [NeZero d] : @QuestionAt ⟨d⟩ (2*d) := by
  have hd := NeZero.pos d
  exact @through_succ_le ⟨d⟩ _ (show d+1 ≤ 2*d by omega)

#print axioms through_succ_subcritical
#print axioms even_through_succ
end PlainFiniteHaefliger
