import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Compact sets of uniformly bounded Lipschitz maps

The source need not be compact. This version uses the compact-open topology
and works on all of Euclidean space. It will be applied to each derivative.
-/

noncomputable section
namespace HaefligerThurston.Factor
open Set Metric
open scoped NNReal

variable {X V : Type*} [MetricSpace X] [NormedAddCommGroup V]

def lipBall (X V : Type*) [MetricSpace X] [NormedAddCommGroup V]
    (M : ℝ) (L : ℝ≥0) : Set C(X,V) :=
  {f | (∀ x, ‖f x‖ ≤ M) ∧ LipschitzWith L f}

theorem compact_lipBall [ProperSpace V] (M : ℝ) (L : ℝ≥0) :
    IsCompact (lipBall X V M L) := by
  apply ArzelaAscoli.isCompact_of_equicontinuous
  · let P : Set (X → V) := {f | (∀ x, ‖f x‖ ≤ M) ∧
        ∀ x y, dist (f x) (f y) ≤ L * dist x y}
    have he : ContinuousMap.toFun '' lipBall X V M L = P := by
      ext f
      constructor
      · rintro ⟨g, hg, rfl⟩
        exact ⟨hg.1, hg.2.dist_le_mul⟩
      · intro hf
        have hl : LipschitzWith L f := LipschitzWith.of_dist_le_mul hf.2
        exact ⟨⟨f, hl.continuous⟩, ⟨hf.1, hl⟩, rfl⟩
    rw [he]
    have hcl : IsClosed P := by
      simp only [P, ofPred_and, ofPred_forall]
      refine IsClosed.inter (isClosed_iInter fun x => ?_)
        (isClosed_iInter fun x => isClosed_iInter fun y => ?_)
      · exact isClosed_le (continuous_apply x).norm continuous_const
      · exact isClosed_le ((continuous_apply x).dist (continuous_apply y)) continuous_const
    apply IsCompact.of_isClosed_subset (isCompact_univ_pi
      (fun _ : X => isCompact_closedBall (0:V) M)) hcl
    intro f hf x _
    rw [mem_closedBall, dist_zero_right]
    exact hf.1 x
  · intro x
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    refine ⟨ε / ((L:ℝ)+1), by positivity, ?_⟩
    intro y hy f
    have h := (lt_div_iff₀ (by positivity : 0 < (L:ℝ)+1)).mp hy
    exact (f.property.2.dist_le_mul x y).trans_lt (by
      rw [dist_comm x y]
      linarith [dist_nonneg (x := y) (y := x)])

end HaefligerThurston.Factor
