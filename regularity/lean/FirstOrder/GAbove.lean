import FirstOrder.Base
import FiniteDirect.AboveEnds

/-! # Detecting framed sphere classes in every positive degree above one

The transfer only needs a filling of the labelled sphere cycle in its
own degree. Free-cube acyclicity in every degree thus removes the
dimension restriction from the spherical comparison at order one.
-/
noncomputable section
namespace HTFirst.Geometry
open FiniteOrderTools FiniteGerms Above Hur.SphereGlue
open FiniteTransport.Box (unitRegion)
open scoped Topology HTFirst

theorem invisible {n m k : ℕ} {d : FramedCover n m (Edge (k+1))} {h : Thick d}
    (p : Transport h)
    (cube : ∀ N, Strip.Acyclic (FiniteTransport.Box.obj (unitRegion n)) N) :
    Invisible d.realize :=
  invisible_transfer (X := FiniteTransport.Box.obj (unitRegion n)) (Y := Framed n) (k := k)
    p.label (cube (k+1) k le_rfl _ p.label_cycle) d.realize (boxReader h.base)
    (reader_good h.base) p.pathReader p.path_good p.first_match p.last_match

theorem kill {n k : ℕ} (hk : 2 ≤ k)
    (cube : ∀ N, Strip.Acyclic (FiniteTransport.Box.obj (unitRegion n)) N)
    (low : ∀ i < k, Subsingleton (π_ i (Framed n) (basepoint n)))
    (rep : ∀ f : C(Edge k,Framed n), ∃ m, ∃ d : FramedCover n m (Edge k),
      Nonempty (Thick d) ∧ f.Homotopic d.realize)
    (real : ∀ {m} {d : FramedCover n m (Edge k)}, ∀ t : Thick d, Nonempty (Transport t)) :
    Subsingleton (π_ k (Framed n) (basepoint n)) := by
  apply detect hk low
  intro f
  obtain ⟨m,d,⟨t⟩,e⟩ := rep f
  obtain ⟨p⟩ := real t
  cases k with
  | zero => omega
  | succ k => exact invisible_homotopic e (invisible p cube)

end HTFirst.Geometry
