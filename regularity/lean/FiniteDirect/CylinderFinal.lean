import FiniteDirect.CylinderAssign
import FiniteDirect.CylinderPrism
import FiniteDirect.CylinderSweep
import FiniteDirect.CylinderSheet
import FiniteDirect.CylinderTrace
import FiniteDirect.CylinderExtract
import FiniteDirect.RecoveryBoundary
import FiniteDirect.RecoveryLocal

/-!
# Comparing spherical chains by a free homotopy

A single finite framed cover is extracted from the homotopy, with
prescribed readings at the two ends. A relative parameter sheet gives
smooth transverse germs on every simplex in the integral prism.
-/
noncomputable section
namespace FiniteDirect.Recovery
open FiniteOrderTools Hur Hur.SphereGlue FiniteGerms FiniteGerms.Front
open FiniteTransport FiniteTransport.Box

variable [FiniteDirect.Regularity]

namespace Cylinder

theorem compare {n k : ℕ} {u : Family n k} {m : Bool → ℕ}
    (d : ∀ c, FramedCover n (m c) (Edge k))
    (t : ∀ c, Trace (u c) (d c) (d c).U)
    (h : (d false).realize.Homotopic (d true).realize) :
    ∃ w : (obj (center n)).Ch (k+1),
      (obj (center n)).d k w = shell (u true) - shell (u false) := by
  let _ : CompactSpace (Edge k) := (sphereHomeo k).symm.compactSpace
  obtain ⟨l,p,hp⟩ := match_of_homotopic d h
  obtain ⟨b⟩ := Buffer.exists_buffer p
  obtain ⟨D⟩ := Registry.exists_registry b
  obtain ⟨L⟩ := lift_ends t (fun c => Classical.choice (hp c)) b
  obtain ⟨S⟩ := Cylinder.relative_sheet L D
  obtain ⟨A⟩ := assignment S
  obtain ⟨P⟩ := sweep k
  exact prism A P

end Cylinder

theorem classify (n k : ℕ) :
    ∃ Φ : {u : Fin (k+2) → Cell n k // Matches u} → C(Edge k,Framed n),
      ∀ u v, (Φ u).Homotopic (Φ v) →
        ∃ w : (obj (center n)).Ch (k+1),
          (obj (center n)).d k w = shell u.val - shell v.val := by
  let U := {u : Fin (k+2) → Cell n k // Matches u}
  choose m d t using fun u : U => boundary_atlas (local_read u.property)
  refine ⟨fun u => (d u).realize, fun u v h => ?_⟩
  let z : Bool → U := fun c => if c then u else v
  exact Cylinder.compare (u := fun c => (z c).val) (m := fun c => m (z c))
    (fun c => d (z c)) (fun c => Classical.choice (t (z c))) h.symm

#print axioms classify
end FiniteDirect.Recovery
