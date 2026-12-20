import FiniteDirect.Recovery
import FiniteDirect.StripPrism

/-! Signed integral chain of a compatible spherical family. -/
noncomputable section
namespace FiniteDirect.Recovery

open FiniteOrderTools Hur Hur.SphereGlue FiniteGerms FiniteTransport FiniteTransport.Box
variable [FiniteDirect.Regularity] {n k : ℕ}

def shell (u : Fin (k+2) → Cell n k) : (obj (center n)).Ch k :=
  ∑ i : Fin (k+2), (-1 : ℤ)^i.val • (obj (center n)).gen (u i)

end FiniteDirect.Recovery
