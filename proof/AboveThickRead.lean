import AboveData
import AboveDetect

/-!
# A spatial germ family associated to a thickened sphere atlas

Along the diagonal, the transport preserves each available coordinate.
Only its restrictions to the closed faces have to be smooth.
-/
noncomputable section
namespace HaefligerThurston.Geometric.Above
open Hur.SphereGlue Filter
open SmoothTransport.Box (unitRegion)
open scoped Topology

variable {n m k : ℕ} {d : FramedCover n m (Edge k)}

structure Transport (h : Thick d) where
  T : Edge k → Edge k → Model n → Model n
  valid : ∀ i : Fin (k+2), SmoothTransport.Box.Valid (unitRegion n)
    (fun a b => T (facet i a) (facet i b))
  carries : ∀ i x, x ∈ d.U i → ∀ z ∈ (unitRegion n).K,
    ∀ᶠ p : Edge k × Edge k × Model n in 𝓝 (x,x,z),
      h.fn i p.2.1 (T p.1 p.2.1 p.2.2) = h.fn i p.1 p.2.2

end HaefligerThurston.Geometric.Above
