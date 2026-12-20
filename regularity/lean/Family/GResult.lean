import Family.GCardinal
import Family.GTransportRank
import Family.MVerified

/-! # Counterexamples to full finite-regularity connectivity

Take d positive, n = 2d, and differentiability d+1. At every basepoint
the first nontrivial homotopy group occurs in degree n+2. Its underlying
set has cardinality continuum. The topological conclusions use recovery
of spatial germs and the reverse strip argument.
-/

noncomputable section
namespace HTFamily
open Cardinal Critical.Component
open scoped Topology

theorem through_succ (d : ℕ) [NeZero d] :
    @PlainFiniteHaefliger.QuestionAt ⟨d⟩ (2*d) :=
  G.through_succ d

theorem first_failure (d : ℕ) [NeZero d] (x : G.Space d) :
    Nontrivial (π_ (2*d+2) (G.Space d) x) :=
  G.nontrivial (M.conclusion_of_strong M.strong_family) x

theorem first_cardinal (d : ℕ) [NeZero d] (x : G.Space d) :
    #(π_ (2*d+2) (G.Space d) x) = 2 ^ ℵ₀ :=
  G.cardinal M.independent_family x

theorem sphere_nonextension (d : ℕ) [NeZero d] :
    ∃ f : C(↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (2*d+3))) 1), G.Space d),
      ¬ ∃ g : C(↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin (2*d+3))) 1), G.Space d),
          ∀ z : ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (2*d+3))) 1),
            g ⟨z.val, Metric.sphere_subset_closedBall z.property⟩ = f z :=
  G.sphere (M.conclusion_of_strong M.strong_family)

theorem degree_in_range (d : ℕ) [NeZero d] : 2*d+2 ≤ 2*(2*d) := by
  have := NeZero.pos d
  omega

theorem plots_rank (d : ℕ) [NeZero d] :
    Module.rank ℤ ↥((source (E d) (d+1)).homology
      (ModuleCat.of ℤ ℤ) 2) = 2 ^ ℵ₀ :=
  G.plots_rank (d := d) M.independent_family

theorem joint_rank (d : ℕ) [NeZero d] :
    Module.rank ℤ ↥((@FiniteTransport.simplicial (G.reg d) (2*d)).homology
      (ModuleCat.of ℤ ℤ) 2) = 2 ^ ℵ₀ :=
  G.joint_rank (d := d) M.independent_family

theorem plots_rank_Q (d : ℕ) [NeZero d] :
    Module.rank ℚ ↥((source (E d) (d+1)).homology
      (ModuleCat.of ℚ ℚ) 2) = 2 ^ ℵ₀ :=
  G.plots_rank_Q (d := d) M.independent_family

theorem joint_rank_Q (d : ℕ) [NeZero d] :
    Module.rank ℚ ↥((@FiniteTransport.simplicial (G.reg d) (2*d)).homology
      (ModuleCat.of ℚ ℚ) 2) = 2 ^ ℵ₀ :=
  G.joint_rank_Q (d := d) M.independent_family

#print axioms through_succ
#print axioms first_failure
#print axioms first_cardinal
#print axioms sphere_nonextension
#print axioms plots_rank
#print axioms joint_rank
#print axioms plots_rank_Q
#print axioms joint_rank_Q
end HTFamily
