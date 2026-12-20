import FirstOrder.ARetimeMovie
import FirstOrder.LBridgeMovie

/-! The order-one retiming is a chain operation and induces the identity
on the reduced homology of arbitrary arrays. -/

noncomputable section
namespace HTFirst.A
open FiniteTransport FiniteOrderTools.Placement.Linear

theorem rt_homol {n p : ℕ} {I : Type} (z : (X n I).complex.cycles p) :
    rt n I z.val - z.val ∈ (X n I).complex.bounds p := by
  refine Local.movie_homol (rtMovie n I) (fun _ => trivial)
    (rt n I) (AddMonoidHom.id _) ?_ ?_ z
  · intro k u
    rw [rtMovie_true, rt_gen]
  · intro k u
    rw [rtMovie_false]
    rfl

theorem rt_d {n : ℕ} {I : Type} (z : (X n I).A) :
    rt n I ((X n I).d z) = (X n I).d (rt n I z) := by
  apply Model.on_gen (f := (rt n I).comp (X n I).d)
    (g := (X n I).d.comp (rt n I)) z
  have gen {k} (u : (X n I).obj k) : rt n I (Model.gen u) =
      Model.gen (M := X n I) (n := k) (retime (n := n) (I := I) (k := k) u) :=
    rt_gen (n := n) (I := I) (k := k) u
  rintro (_|k) u
  · rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, Model.d_vertex, map_zero, gen]
    exact (Model.d_vertex (M := X n I) _).symm
  · rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, Model.d_succ, map_sum, gen]
    refine Eq.trans ?_ (Model.d_succ (M := X n I) (n := k) _).symm
    apply Finset.sum_congr rfl
    intro j _
    rw [map_zsmul, gen]
    exact congrArg (fun v : Arr n I k => (-1:ℤ)^j.val • Model.gen (M := X n I) v)
      (retime_face (n := n) (I := I) u j)

end HTFirst.A
