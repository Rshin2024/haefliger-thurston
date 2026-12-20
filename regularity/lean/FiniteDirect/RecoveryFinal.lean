import FiniteDirect.RecoveryLink
import FiniteDirect.RecoverySheet

/-!
# Recovering integral cube fillings from low homotopy of the germ fiber

The transversals are read first over spatial zero, then on a common
spatial cube by a finite-chain rescaling. There is no comparison theorem
or gap assumption in this implication.
-/
noncomputable section
namespace FiniteDirect.Recovery
open FiniteOrderTools Hur Hur.SphereGlue FiniteGerms
open FiniteTransport FiniteTransport.Box
open scoped Topology
variable [FiniteDirect.Regularity]

theorem relative (n k : ℕ) : Relative n k := fun t D => relative_sheet t D

theorem acyclic_of_connectivity (n N : ℕ) (hn : 0 < n)
    (y : PlainFiniteHaefliger.Framed n)
    (h : ∀ i ≤ N, Subsingleton (π_ i (PlainFiniteHaefliger.Framed n) y)) :
    Strip.Acyclic (Box.obj (unitRegion n)) N :=
  acyclic_of_relative n N hn (fun k _ => relative n k) y h

theorem acyclic_of_framed (n N : ℕ) (hn : 0 < n)
    (y : Framed n) (h : ∀ i ≤ N, Subsingleton (π_ i (Framed n) y)) :
    Strip.Acyclic (Box.obj (unitRegion n)) N :=
  acyclic_unit (acyclic_at_center
    (fun k hk => boundary_fill (relative n k) (null_of_pi hn y (h k hk))))

end FiniteDirect.Recovery

#print axioms FiniteDirect.Recovery.acyclic_of_connectivity
#print axioms FiniteDirect.Recovery.acyclic_of_framed
