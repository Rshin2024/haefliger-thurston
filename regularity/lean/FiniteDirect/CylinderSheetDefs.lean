import FiniteDirect.CylinderData

/-! Boundary mixture and the selected inverse branch at both ends. -/
noncomputable section
namespace FiniteDirect.Recovery.Cylinder
open FiniteOrderTools Hur Hur.SphereGlue FiniteGerms FiniteGerms.Front
open FiniteTransport FiniteTransport.Box Filter Set
open scoped Topology ContDiff unitInterval

variable [FiniteDirect.Regularity] {n m k : ℕ}
    {u : Family n k} {d : FramedCover n m (X k)} {b : Buffer d}

def mixture (t : Lift u d b) (A : Space k → Param n m)
    (p : Space k × Model n) : Param n m :=
  ((A p.1).1, ∑ i, (A p.1).1 i (t.φ i p))

def Branch (D : Registry b) (A : Space k → Param n m) : Prop :=
  ∀ c (x : Edge k), ((A (coord (inc c x))).1,d.v (D.patch (inc c x)).anchor (inc c x)) ∈
    (D.patch (inc c x)).F.map.source

end FiniteDirect.Recovery.Cylinder
