import Family.MHurCore
import Family.MClassFactor

/-!
# Surjectivity onto integral singular homology in the first possible degree

For every (m+1)-connected space a homomorphism from the (m+2)-nd
homotopy group onto integral homology in that degree exists. The
construction uses based simplices, cocycle factorization and coherent
straightening, and applies without separation hypotheses.
-/
noncomputable section
namespace HTFamily.M
open scoped Topology

theorem hurewicz_surjective {Y : Type} [TopologicalSpace Y] {m : ℕ} (y : Y)
    (low : ∀ i < m+2, Subsingleton (π_ i Y y)) :
    ∃ f : Additive (π_ (m+2) Y y) →+
      ↥((TopCat.toSSet.obj (TopCat.of Y)).homology (ModuleCat.of ℤ ℤ) (m+2)),
      Function.Surjective f :=
  hurewicz_of_factor y low (fun w hw => based_factor y w hw)

#print axioms hurewicz_surjective

end HTFamily.M
