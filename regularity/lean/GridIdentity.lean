import GridLift
import DiagramProject

/-! The actual subdivision as a homotopy in the ambient module.
Outside the subspace of genuine families a formal correction on one
fixed index gives an everywhere-defined identity. It vanishes on
every family that occurs geometrically. -/
noncomputable section
namespace HaefligerThurston.Diagram.Grid
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open HaefligerThurston.AffinePlot.Stairs
variable {X Y V Ω : Type} {n m k : ℕ}
variable {G A : Type} [Group G] [Monoid A] {π : G →* A}

variable {B : Type} [Fintype B] [Nonempty B]
namespace Selectors
variable (s : Selectors Ω B) (E : Evaluation Ω G) (e : Function.Injective π)


lemma identity {z : Orbit π} (u : z ∈ genuine π) :
    face π (s.track E e z) + s.track E e (face π z) =
      z - ∑ i, s.push E e i z := by
  obtain ⟨x,rfl⟩ := u
  simp only [track,push,AddMonoidHom.comp_apply,←Morph.pass_face,retract,←map_sum,
    s.summed E,←map_sub,←map_add,orbit_homotopy]

def error : Orbit π →+ Orbit π :=
  AddMonoidHom.id _ - ∑ i, s.push E e i -
    ((face π).comp (s.track E e) + (s.track E e).comp (face π))

lemma error_val (z : Orbit π) :
    s.error E e z = z - ∑ i, s.push E e i z -
      (face π (s.track E e z) + s.track E e (face π z)) := by
  have h : (∑ i, s.push E e i) z = ∑ i, s.push E e i z :=
    map_sum (AddMonoidHom.eval z) _ _
  simp only [error,AddMonoidHom.sub_apply,AddMonoidHom.add_apply,h,
    AddMonoidHom.id_apply,AddMonoidHom.comp_apply]

lemma genuine_zero {z : Orbit π} (u : z ∈ genuine π) : s.error E e z = 0 := by
  rw [error_val,s.identity E e u,sub_self]

lemma error_degree {z : Orbit π} (u : z ∈ Orbit.grade π n) :
    s.error E e z ∈ Orbit.grade π n := by
  rw [error_val]
  refine AddSubgroup.sub_mem _ (AddSubgroup.sub_mem _ u (sum_mem (fun i _ => s.push_degree E e i u)))
    (AddSubgroup.add_mem _ ((vertical π).down (s.path_degree E e u)) ?_)
  cases n with
  | zero =>
    rw [show face π z = 0 from (vertical π).bottom u,map_zero]
    exact AddSubgroup.zero_mem _
  | succ n => exact s.path_degree E e ((vertical π).down u)

open scoped Classical

def slice (b i : B) : Orbit π →+ Orbit π :=
  s.push E e i + if i=b then s.error E e else 0

lemma slice_degree (b i : B) {z : Orbit π} (u : z ∈ Orbit.grade π n) :
    s.slice E e b i z ∈ Orbit.grade π n := by
  rw [slice,AddMonoidHom.add_apply]
  apply AddSubgroup.add_mem _ (s.push_degree E e i u)
  split
  · exact s.error_degree E e u
  · exact AddSubgroup.zero_mem _

lemma slice_eq (b i : B) {z : Orbit π} (u : z ∈ genuine π) :
    s.slice E e b i z = s.push E e i z := by
  rw [slice,AddMonoidHom.add_apply]
  split
  · rw [s.genuine_zero E e u,add_zero]
  · rw [AddMonoidHom.zero_apply,add_zero]

theorem full (b : B) (z : Orbit π) :
    face π (s.track E e z) + s.track E e (face π z) = z - ∑ i, s.slice E e b i z := by
  have h (i : B) : (if i=b then s.error E e else 0) z = if i=b then s.error E e z else 0 := by
    split <;> rfl
  simp only [slice,AddMonoidHom.add_apply,h,Finset.sum_add_distrib,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true,error_val]
  abel

end Selectors
end HaefligerThurston.Diagram.Grid
