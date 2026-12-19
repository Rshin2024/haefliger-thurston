import WallAnchor

/-! A graded section and the first vertical correction on the
Alexander–Whitney image. Each uses only the first base vertex. -/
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


def liftBase (s : Mark X) := byHead (fun b => C.stack (C.anchor s b))

lemma liftBase_val (s : Mark X) (b : B) (bs : List B) :
    C.liftBase s (simplex (b::bs)) = C.stack (C.anchor s b) (simplex (b::bs)) :=
  byHead_value _ _ _

lemma onto_lift (s : Mark X) (y : Normal B) : C.ontoBase s (C.liftBase s y) = y := by
  induction y using normal_induction with
  | zero => simp
  | neg _ ih => rw [map_neg,map_neg,ih]
  | add _ _ ih ik => rw [map_add,map_add,ih,ik]
  | init b bs => rw [liftBase_val,onto_stack,anchor_eps,one_zsmul]

lemma grade_lift (s : Mark X) (e : y ∈ level B n) :
    C.liftBase s y ∈ graded (shape G) h n := by
  apply map_of_span _ e
  rintro _ ⟨b,g,_,rfl⟩
  cases b with
  | nil => simp at g
  | cons b bs =>
    rw [liftBase_val]
    have t := C.stack_grade (C.anchor_grade s b) (simplex_grade g)
    rwa [zero_add] at t

lemma lifted_image (s : Mark X) (y : Normal B) : C.liftBase s y ∈ image C.project I := by
  induction y using normal_induction with
  | zero => simp
  | neg _ ih => rw [map_neg];exact AddSubgroup.neg_mem _ ih
  | add _ _ ih ik => rw [map_add];exact AddSubgroup.add_mem _ ih ik
  | init b bs => rw [liftBase_val];exact C.projected_stack _ _

def fiber (A : Contraction s) : Col I Z →+ Normal B →+ Col I G :=
  withHead (fun b => C.stack.comp (C.localH A b))

def h0 (A : Contraction s) := C.applyCuts (C.fiber A)

lemma h0_formula (A : Contraction s) (x : Col I Z) (b : B) (bs : List B) :
    C.h0 A (C.stack x (simplex (b::bs))) =
      C.stack (C.localH A b x) (simplex (b::bs)) := by
  rw [h0,cuts_stack,fiber,withHead_value];rfl

def initial (A : Contraction s) : Retreat (SplitColumns.complex h (C.extendMatrix X)) where
  h := C.h0 A
  J := ⊥
  stable _ e := by rw [AddSubgroup.mem_bot.mp e,map_zero];exact AddSubgroup.zero_mem _
  off _ e := by rw [AddSubgroup.mem_bot.mp e,map_zero]

end Coords
end HaefligerThurston.Wall.Tuples
