import FiniteDirect.RelationsPolyDetectCore
import FiniteDirect.RelationsPolyFace
import FiniteDirect.RelationsPolyNatural

/-! # The polynomial marks detect equality of the represented points

Each simplex point belongs to the relative interior of an ordered face.
Restricting both representatives to their positive faces turns equal
marks into equality of their actual image points.
-/

noncomputable section
namespace FiniteDirect.Recovery.Relations.Poly
open FiniteTransport

variable {A Y : Type} [TopologicalSpace Y] {q : ℕ}

/-- Equal polynomial marks force equal values of the original maps, even
if the two points lie on different faces. -/
theorem detects (g : A → C(Δ q,Y)) (a b : A) (x y : Δ q)
    (h : marks g (g a) x.val = marks g (g b) y.val) : g a x = g b y := by
  obtain ⟨p,v,u,hu,rfl⟩ := interior_face x
  obtain ⟨j,w,t,ht,rfl⟩ := interior_face y
  rw [marks_map, marks_map] at h
  exact positive_detects g a b v w u t hu ht h

end FiniteDirect.Recovery.Relations.Poly
