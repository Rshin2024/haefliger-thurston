import FiniteDirect.Order
import FiniteDirect.RankOneRoute
import FiniteDirect.RankOneLoops
import FiniteDirect.ReadCut

/-!
# The criterion on a finite framed cover

At a point choose a positive vertex and reach the given weighted point
from that vertex. Triangle coherence makes the class independent of the
chosen vertex. A fixed positive index and fixed local completion of the
string give a continuous representative on a neighborhood.
-/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteOrderTools.FiniteGerms.RankOne
open Hur Filter Set
open scoped Topology unitInterval

variable {n m : ℕ} {o : Framed n} {X : Type} [TopologicalSpace X]

namespace Connector
variable (C : Connector o) (d : FramedCover n m X)

theorem guided (h : C.Coherent) : Guided o d.realize := by
  choose s hs using d.matched
  choose i hi using d.exists_active
  refine ⟨fun x => C.via (hs x) (i x),fun x => ?_⟩
  obtain ⟨r,hr⟩ := d.choose x
  have hc : Continuous (fun y => (d.w y).val (i x)) :=
    (continuous_apply _).comp d.w.continuous.subtype_val
  have hx : ∀ᶠ y in 𝓝 x, (d.w y).val (i x) ≠ 0 :=
    (isOpen_ne_fun hc continuous_const).mem_nhds (hi x)
  obtain ⟨U,hu,ho,hx'⟩ := mem_nhds_iff.mp (hr.and hx)
  let y (u : U) : d.Zone r := ⟨u.val,(hu u.property).1⟩
  have hy : Continuous y := continuous_subtype_val.subtype_mk _
  have matchU (u : U) : d.Matches u.val (d.onZone r (y u)) :=
    d.selected_matches r u.val (y u).property
  refine ⟨U,ho,hx',fun u => C.via (matchU u) (i x),?_,?_⟩
  · exact C.route_cont (fun u => d.onZone r (y u)) (i x) (fun u : U => d.w u.val)
      ((d.zone_str r).comp hy) (fun j => (d.zone_M r j).comp hy)
      (d.w.continuous.comp continuous_subtype_val)
  intro u
  change (C.via (hs u.val) (i u.val)).Homotopic (C.via (matchU u) (i x))
  rw [C.via_eq (matchU u) (hs u.val) (hu u.property).2]
  exact C.route_class h (s u.val) (i u.val) (i x) (d.w u.val)

theorem loops (h : C.Coherent) (x : Framed n) :
    Subsingleton (π_ 1 (Framed n) x) := by
  apply loops_of_guided o _ x
  intro f
  obtain ⟨m,d,e⟩ := FiniteGerms.extract f
  exact (C.guided d h).transfer e.symm

end Connector
end FiniteOrderTools.FiniteGerms.RankOne
