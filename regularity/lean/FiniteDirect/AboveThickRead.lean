import FiniteDirect.Order
import FiniteDirect.AboveData
import FiniteDirect.AboveDetect

/-!
# A spatial germ family associated to a thickened sphere atlas

Along the diagonal, the transport preserves each available coordinate.
Only its restrictions to the closed faces have to be Cʳ.
-/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteOrderTools.FiniteGerms.Above
open Hur.SphereGlue Filter
open FiniteTransport.Box (unitRegion)
open scoped Topology

variable {n m k : ℕ} {d : FramedCover n m (Edge k)}

structure Transport (h : Thick d) where
  T : Edge k → Edge k → Model n → Model n
  valid : ∀ i : Fin (k+2), FiniteTransport.Box.Valid (unitRegion n)
    (fun a b => T (facet i a) (facet i b))
  carries : ∀ i x, x ∈ d.U i → ∀ z ∈ (unitRegion n).K,
    ∀ᶠ p : Edge k × Edge k × Model n in 𝓝 (x,x,z),
      h.fn i p.2.1 (T p.1 p.2.1 p.2.2) = h.fn i p.1 p.2.2

end FiniteOrderTools.FiniteGerms.Above
