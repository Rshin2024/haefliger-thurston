import FiniteDirect.RelationsCompare
import FiniteDirect.RelationsCycle
import FiniteDirect.RecoveryBoundary
import FiniteDirect.RecoveryLocal

/-!
# Every integral homology relation among the realized spheres is reflected

Each spherical family of transverse germs gets a single singular cycle
in the actual framed germ space. A relation can involve arbitrarily
many such cycles and any integral coefficients. The choices defining
the cycles are made before the relation and its primitive are supplied.
-/
noncomputable section
namespace FiniteDirect.Recovery

open FiniteOrderTools Hur Hur.SphereGlue FiniteGerms
open FiniteTransport FiniteTransport.Box

variable [FiniteDirect.Regularity]

theorem classify_relations (n k : ℕ) :
    ∃ Φ : {u : Fin (k+3) → Cell n (k+1) // Matches u} →
        (Above.sing (Framed n)).Ch (k+1),
      (∀ u, (Above.sing (Framed n)).d k (Φ u) = 0) ∧
      ∀ (ι : Type) [Fintype ι] (u : ι → {u : Fin (k+3) → Cell n (k+1) // Matches u})
        (a : ι → ℤ),
        (∃ w : (Above.sing (Framed n)).Ch (k+2),
          (Above.sing (Framed n)).d (k+1) w = ∑ i, a i • Φ (u i)) →
        ∃ w : (obj (center n)).Ch (k+2),
          (obj (center n)).d (k+1) w = ∑ i, a i • shell (u i).val := by
  let U := {u : Fin (k+3) → Cell n (k+1) // Matches u}
  choose m d t using fun u : U => boundary_atlas (local_read u.property)
  refine ⟨fun u => Relations.fundamental (d u).realize,
    fun u => Relations.fundamental_cycle (d u).realize,?_⟩
  intro ι _ u a hw
  obtain ⟨w,h⟩ := hw
  exact Relations.relation (u := fun c => (u c).val) (m := fun c => m (u c))
    (fun c => d (u c)) (fun c => Classical.choice (t (u c))) a w h

#print axioms classify_relations
end FiniteDirect.Recovery
