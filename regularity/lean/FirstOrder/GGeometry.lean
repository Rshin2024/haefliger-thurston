import FirstOrder.GWalls
import FirstOrder.GAbove
import FiniteDirect.DirectAnswer
import FiniteDirect.RecoveryExtractNull

/-!
# From joint order-one transport fillings to all homotopy degrees

At the origin, only degrees zero and one need separate geometric arguments.
In higher degrees we test the sphere using a filling in its own degree.
Free nullhomotopies then give the result at every basepoint.
-/
noncomputable section
namespace HTFirst.Geometry
open FiniteOrderTools FiniteGerms
open scoped Topology HTFirst

private theorem at_origin (n : ℕ) (hn : 0 < n)
    (hc : ∀ N, Strip.Acyclic (FiniteTransport.Box.obj (FiniteTransport.Box.unitRegion n)) N)
    (k : ℕ) : Subsingleton (π_ k (Framed n) (basepoint n)) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rcases k with _ | (_ | j)
    · exact Front.through_lower 0 n hn
    · rcases Nat.eq_or_lt_of_le hn with e | h
      · subst n
        exact rank_one_loop
      · exact Front.through_lower 1 n h
    · exact kill (by omega) hc ih Front.thick_family (fun t => t.transport)

theorem first_order (n : ℕ) (hn : 0 < n)
    (joint : ∀ N, Strip.Acyclic (FiniteTransport.Box.transports n) N)
    (x : @PlainFiniteHaefliger.Framed ⟨0⟩ n) (k : ℕ) :
    Subsingleton (π_ k (@PlainFiniteHaefliger.Framed ⟨0⟩ n) x) := by
  have rim : Direct.UpTo (Framed n) k := fun j _ =>
    FiniteDirect.Recovery.null_of_pi hn (basepoint n) (at_origin n hn (cube joint) j)
  exact (PlainFiniteHaefliger.homotopyEquivAt n x k).subsingleton_congr.mpr
    (rim.all_points (PlainFiniteHaefliger.fiberHomeo n x) k le_rfl)

#print axioms first_order
end HTFirst.Geometry
