import WallCentralHead

/-! Explicit descent along the first-face flag of a base tuple. -/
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


lemma q_end (A : Contraction s) (u : x ∈ graded (shape Z) h n)
    (v : s.eps x = 0) (b : B) :
    (C.initial A).q (C.stack x (simplex [b])) = 0 := by
  rw [C.q_core A u v,d_point,map_zero,map_zero,map_zero,sub_zero,map_zero]

lemma q_step (A : Contraction s) (u : x ∈ graded (shape Z) h n)
    (v : s.eps x = 0) (b c : B) (cs : List B) :
    (C.initial A).q (C.stack x (simplex (b::c::cs))) =
      sign _ n (C.stack (C.localH A b x - C.localH A c x) (simplex (c::cs))) := by
  rw [q_core _ _ u v]
  have k := C.h0_based A x b (boundary_remainder b c cs)
  rw [map_sub,map_sub,map_sub,h0_formula] at k
  rw [map_sub C.stack,AddMonoidHom.sub_apply]
  congr 1
  rw [sub_eq_iff_eq_add.mp k]
  abel

theorem step_stack (A : Contraction s) (u : x ∈ graded (shape Z) h n)
    (v : s.eps x = 0) (b : B) (bs : List B) :
    (C.initial A).step (bs.length+1) (C.stack x (simplex (b::bs))) = 0 := by
  induction bs generalizing b n x with
  | nil => exact C.q_end A u v b
  | cons c cs ih =>
    rw [List.length_cons,Retreat.step_next,q_step _ _ u v,sign_natural]
    have e := (graded _ _ _).sub_mem (C.local_degree A b u) (C.local_degree A c u)
    rw [ih e (s.eps_positive e),map_zero]

end Coords
end HaefligerThurston.Wall.Tuples
