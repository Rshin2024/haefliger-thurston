import FiniteDirect.Order
import FiniteDirect.BoxData
import FiniteDirect.FrameData
import FiniteCritical.HurSphereGlue

/-!
# A Cʳ transverse family on a parameter sphere

The transverse coordinate is only prescribed up to germs at the spatial
cube. Its derivative at the spatial origin transports one fixed frame
to the frame at the corresponding object of the classifying atlas.
-/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteOrderTools.FiniteGerms.Above
open scoped Topology ContDiff
open Hur.SphereGlue Filter
open FiniteTransport (Parameters)
open FiniteTransport.Box (unitRegion)

variable {n m k : ℕ}

structure Thick (d : FramedCover n m (Edge k)) where
  base : FiniteGerms.GL (Model n)
  fn : IX m → Edge k → Model n → Model n
  smooth : ∀ i x, x ∈ d.U i → ∀ z ∈ (unitRegion n).K,
    ∃ g : Parameters (k+1) × Model n → Model n,
      (∀ᶠ p in 𝓝 (x.val.val,z), ContDiffAt ℝ FiniteDirect.order g p) ∧
      ∀ᶠ p : Edge k × Model n in 𝓝 (x,z), g (p.1.val.val,p.2) = fn i p.1 p.2
  invertible : ∀ i x, x ∈ d.U i → ∀ z ∈ (unitRegion n).K,
    IsUnit (fderiv ℝ (fn i x) z)
  value : ∀ i x, x ∈ d.U i → fn i x 0 = d.v i x
  frame : ∀ i x, x ∈ d.U i →
    fderiv ℝ (fn i x) 0 * base.val = (d.M i x).val
  overlap : ∀ i j x, x ∈ d.U i → x ∈ d.U j → ∀ z ∈ (unitRegion n).K,
    ∃ (g : Chart (Model n)) (h : d.v i x ∈ g.map.source),
      d.a i j x = germ g (d.v i x) h ∧ fn i x z ∈ g.map.source ∧
        ∀ᶠ p : Edge k × Model n in 𝓝 (x,z), g.map (fn i p.1 p.2) = fn j p.1 p.2

end FiniteOrderTools.FiniteGerms.Above
