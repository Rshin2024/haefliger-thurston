import FiniteDirect.RelationsData

/-! Boundary mixture and the selected inverse branch along every marked sphere. -/
noncomputable section
namespace FiniteDirect.Recovery.Relations
open FiniteOrderTools Hur Hur.SphereGlue FiniteGerms FiniteGerms.Front
open FiniteTransport FiniteTransport.Box Filter Set
open scoped Topology ContDiff unitInterval

variable [FiniteDirect.Regularity] {J ι : Type} [Fintype J] [Fintype ι]
    {n m k : ℕ} {B : Board J ι k}
    {u : Family ι n k} {d : FramedCover n m (X B)} {b : Buffer d}

def mixture (t : Lift B u d b) (A : Space J ι k → Param n m)
    (p : Space J ι k × Model n) : Param n m :=
  ((A p.1).1, ∑ i, (A p.1).1 i (t.φ i p))

def Branch (D : Registry b) (A : Space J ι k → Param n m) : Prop :=
  ∀ c (x : Edge k), ((A (coord (inc B c x))).1,d.v (D.patch (inc B c x)).anchor (inc B c x)) ∈
    (D.patch (inc B c x)).F.map.source

end FiniteDirect.Recovery.Relations
