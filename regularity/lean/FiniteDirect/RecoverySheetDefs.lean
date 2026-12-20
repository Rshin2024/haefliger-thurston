import FiniteDirect.Recovery

/-! Boundary mixture and the domain of its selected inverse branch. -/

noncomputable section
namespace FiniteDirect.Recovery

open FiniteOrderTools Hur Hur.SphereGlue FiniteGerms FiniteGerms.Front
open FiniteTransport FiniteTransport.Box Filter Set
open scoped Topology ContDiff

variable [FiniteDirect.Regularity] {n m k : ℕ}
    {u : Fin (k+2) → Cell n k} {d : FramedCover n m (Disk k)} {b : Buffer d}


/-- Evaluate the coefficient family against the boundary charts. -/
def mixture (t : DiskTrace u d b) (A : Parameters (k+1) → Param n m)
    (p : Parameters (k+1) × Model n) : Param n m :=
  ((A p.1).1, ∑ i, (A p.1).1 i (t.φ i p))

/-- The ideal anchor value remains on the selected local inverse branch. -/
def Branch (D : Registry b) (A : Parameters (k+1) → Param n m) : Prop :=
  ∀ x : Edge k, ((A x.val.val).1,d.v (D.patch x.val).anchor x.val) ∈
    (D.patch x.val).F.map.source

end FiniteDirect.Recovery
