import Orbit.BColumnMul
import Orbit.BColumnHit
import Orbit.BMass
import Orbit.QRows

/-! # From the selected column to a nonzero invariant tensor test -/
noncomputable section
namespace HTOrbit.B

variable {d : Shape} {G : Type} [Group G] [Countable G]
    {F : I d → G} {flatG : G → Prop}

theorem test_of_profile (P : Profile d G F flatG)
    (sel : V.Selection G (G × I d × Ind d)) : Nonempty (Test (d:=d) F flatG) := by
  obtain ⟨c,C,hc,hC,hS,hSp,hSf,hbound⟩ := P.region_bounds
  obtain ⟨ε,he,_,hmass⟩ := mass_pos d.n d.two hc hC
  obtain ⟨x,v,hv⟩ := sel P.space P.K P.rows (P.region c) hS hSp hSf ε he
  refine ⟨{
    Q := P.space.O x
    ρ := P.space.ρ x
    A := jacAt P x
    pos := fun h _ => P.A_pos h _
    W := column P x v
    law := column_law P x v hv
    sq := fun g i j => hv.square (g,i,j)
    zero := column_zero P x v
    b := fun u => weight P x u * v u
    hit := column_hit P x v
    mass := hmass _ (P.space.o x) v (weight P x) hv.diag hv.bound ?_ }⟩
  exact fun u hu => (hbound _ (hv.support u hu)).2

end HTOrbit.B
