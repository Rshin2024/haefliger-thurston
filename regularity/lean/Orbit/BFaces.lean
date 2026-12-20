import Orbit.BFacesAlg
import Orbit.BTransport

/-! The determinant contraction gives a cocycle on the integral group bar. -/
noncomputable section
namespace HTOrbit.B.Test

variable {d : Shape} {G : Type} [Group G] {F : I d → G} {flatG : G → Prop}

theorem term_face (T : Test (d := d) F flatG) (b : Fin (d.p+1) → G) (x : T.Q) :
    (∑ j : Fin (d.p+2), (-1:ℝ)^j.val * T.term (M.face j b) (T.ρ (faceTail b j) x)) = 0 :=
  T.term_face_of_transport transport_sub detCup_transport b x

/-- The omitted right factor acts by a permutation of the orbit. Absolute
summability allows each face to be reindexed by this permutation. -/
theorem cup_face (T : Test (d := d) F flatG) (b : Fin (d.p+1) → G) :
    (∑ j : Fin (d.p+2), (-1:ℝ)^j.val * T.cup (M.face j b)) = 0 :=
  sum_reindexed (fun j : Fin (d.p+2) => (-1:ℝ)^j.val)
    (fun j => T.term (M.face j b)) (fun j => T.ρ (faceTail b j))
    (fun j => T.term_summable (M.face j b)) (T.term_face b)

end HTOrbit.B.Test
