import Orbit.GBase
import Endpoint.EComparison
import Gap.Answer

/-! # Lower connectivity and the joint transport bound it implies -/
noncomputable section
namespace HTOrbit.G
open FiniteOrderTools
open scoped Topology

def Low (d : Shape) : Prop :=
  ∀ (x : Space d) (i : ℕ), i < d.n+d.p → Subsingleton (π_ i (Space d) x)

theorem Low.joint {d : Shape} (low : Low d) : Strip.Acyclic (joint d) (d.p-1) := by
  let _ := reg d
  let y := PlainFiniteHaefliger.basepoint d.n
  apply (HTEndpoint.through_iff_joint d.n (d.p-1) d.hn y).mp
  intro i hi
  have hp := d.hp
  exact low y i (by omega)

/-- For the plane the extra connectivity degree reaches every degree below four. -/
theorem low_plane (d : Shape) (hn : d.n = 2) : Low d := by
  intro x i hi
  exact FinitePerfect.connectivity d.n (d.d+1) d.hn (Nat.succ_pos _) x i
    (by unfold Shape.p at hi; omega)

end HTOrbit.G
