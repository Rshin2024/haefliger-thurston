import WallCentralGrade

/-! The q+1 step bound on the reduced part of the entire shuffle
image. The splitting is used before reduction to pure tensors. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples
open Finsupp HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples Tensor
variable {Z B G I J : Type} [Monoid Z] [Monoid B] [Monoid G]
    {h : I → ℕ} {l : J → ℕ} {n m k p r q : ℕ}

namespace Coords
variable (C : Coords Z B G) {X : Matrix (shape Z) h} {s : Mark X}
    {A : Contraction s} {x : Col I Z} {y : Normal B} {z : Col I G}
open SplitColumns
variable {V : Type} [AddCommGroup V]


def reduce (s : Mark X) :=
  AddMonoidHom.id _ - (C.liftBase s).comp (C.ontoBase s)

lemma reduce_value (s : Mark X) (z : Col I G) :
    C.reduce s z = z - C.liftBase s (C.ontoBase s z) := rfl

lemma reduce_on (s : Mark X) (e : C.ontoBase s z = 0) : C.reduce s z = z := by
  rw [reduce_value,e,map_zero,sub_zero]

lemma reduce_killed (s : Mark X) (z : Col I G) : C.ontoBase s (C.reduce s z) = 0 := by
  rw [reduce_value,map_sub,C.onto_lift,sub_self]

lemma reduce_image (s : Mark X) (u : z ∈ image C.project I) : C.reduce s z ∈ image C.project I :=
  AddSubgroup.sub_mem _ u (C.lifted_image s _)

lemma onto_grade (s : Mark X) (a : z ∈ graded (shape G) h n) :
    C.ontoBase s z ∈ level B n := by
  have e := piece_value a s.at0
  rw [part,s.low0,ite_eq_left (Nat.zero_le _),Nat.sub_zero] at e
  exact induced_level C.lower e

lemma reduce_grade (s : Mark X) (a : z ∈ graded (shape G) h n) :
    C.reduce s z ∈ graded (shape G) h n :=
  AddSubgroup.sub_mem _ a (C.grade_lift s (C.onto_grade s a))

lemma reduce_stack (s : Mark X) (x : Col I Z) (b : B) (bs : List B) :
    C.reduce s (C.stack x (simplex (b::bs))) =
      C.stack (x - s.eps x • C.anchor s b) (simplex (b::bs)) := by
  rw [reduce_value,onto_stack,map_zsmul,liftBase_val,map_sub,map_zsmul,
    AddMonoidHom.sub_apply,AddMonoidHom.smul_apply]

lemma reduce_single (s : Mark X) (a : x ∈ graded (shape Z) h k) (b : B) :
    x - s.eps x • C.anchor s b ∈ graded (shape Z) h k := by
  cases k with
  | zero => exact AddSubgroup.sub_mem _ a (AddSubgroup.zsmul_mem _ (C.anchor_grade s b) _)
  | succ k => rw [s.eps_positive a,zero_smul,sub_zero];exact a

theorem initial_stops (A : Contraction s) (u : z ∈ image C.project I)
    (a : z ∈ graded (shape G) h n) (e : C.ontoBase s z = 0) :
    (C.initial A).step (n+1) z = 0 := by
  rw [←C.reduce_on s e]
  rw [←AddMonoidHom.comp_apply ((C.initial A).step (n+1)) (C.reduce s)]
  apply AddMonoidHom.mem_ker.mp
  apply C.image_grade a u
  intro k m r x w y b
  apply map_of_span _ b
  rintro _ ⟨t,t',_,rfl⟩
  cases t with
  | nil => simp at t'
  | cons b bs =>
    apply AddMonoidHom.mem_ker.mpr
    rw [AddMonoidHom.comp_apply,C.reduce_stack]
    have d := C.step_stack A (C.reduce_single s w b) (C.anchor_complement s x b) b bs
    have v := (C.initial A).stabilize (n:=bs.length+1) (z:=C.stack
      (x - s.eps x • C.anchor s b) (simplex (b::bs))) (by
        rw [d];exact AddSubgroup.zero_mem _) (show bs.length+1 ≤ n+1 by
          rw [List.length_cons] at t';omega)
    exact v.1.trans d

end Coords
end HaefligerThurston.Wall.Tuples
