import Family.GPlainRank
import FiniteDirect.RelationsFinal

/-!
# Continuum rank of the first nontrivial homotopy group

The geometric recovery theorem for finite relations applies to any
finite integral combination of the chosen sphere cycles. The conclusion
uses the independent presentation of the derivative path-space fiber.
-/
noncomputable section
namespace HTFamily
open Cardinal
open scoped Topology

private theorem reflected (d : ℕ) :
    @G.Reflects (G.reg d) (2*d) (2*d+1) :=
  @FiniteDirect.Recovery.classify_relations (G.reg d) (2*d) (2*d+1)

theorem first_rank (d : ℕ) [NeZero d] (x : G.Space d) :
    Module.rank ℤ (Additive (π_ (2*d+2) (G.Space d) x)) = 2 ^ ℵ₀ :=
  G.rank_of_reflection x (reflected d)

theorem first_free (d : ℕ) [NeZero d] (x : G.Space d) :
    ∃ L : ((ℕ → Bool) →₀ ℤ) →ₗ[ℤ] Additive (π_ (2*d+2) (G.Space d) x),
      Function.Injective L :=
  G.free_of_reflection x (reflected d)

theorem first_homology_rank (d : ℕ) [NeZero d] :
    Module.rank ℤ ↥((TopCat.toSSet.obj (TopCat.of (G.Space d))).homology
      (ModuleCat.of ℤ ℤ) (2*d+2)) = 2 ^ ℵ₀ :=
  G.plain_rank_of_reflection d (reflected d)

#print axioms first_rank
#print axioms first_free
#print axioms first_homology_rank

end HTFamily
