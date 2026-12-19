import WallCentralOrigin

/-! Only deletion of the first vertex changes the reference. -/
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


lemma anchor_complement (s : Mark X) (x : Col I Z) (b : B) :
    s.eps (x - s.eps x • C.anchor s b) = 0 := by
  rw [map_sub,map_zsmul,anchor_eps,zsmul_eq_mul,Int.cast_id,mul_one,sub_self]

lemma h0_based (A : Contraction s) (x : Col I Z) (b : B) (e : y ∈ based b) :
    C.h0 A (C.stack x y) = C.stack (C.localH A b x) y := by
  change ((C.h0 A).comp (C.stack x)) y = _
  apply eq_of_span _ e
  rintro _ ⟨bs,rfl⟩
  exact C.h0_formula A x b bs

lemma boundary_remainder (b c : B) (cs : List B) :
    d B (simplex (b::c::cs)) - simplex (c::cs) ∈ based b := by
  have e := HaefligerThurston.Refinement.Tuples.contraction b (simplex (c::cs))
  rw [cone_simplex] at e
  rw [eq_sub_of_add_eq e,show ∀ a u v : Normal B, a-u-v-a= -u-v by
    intro;intros;abel]
  apply AddSubgroup.sub_mem
  · apply AddSubgroup.neg_mem
    change q B (eps B _ • word [b]) ∈ based b
    rw [map_zsmul]
    exact AddSubgroup.zsmul_mem _ (head_simplex b []) _
  · generalize d B (simplex (c::cs)) = z
    induction z using normal_induction with
    | zero => simp
    | neg _ ih => rw [map_neg];exact AddSubgroup.neg_mem _ ih
    | add _ _ ih ik => rw [map_add];exact AddSubgroup.add_mem _ ih ik
    | init y ys => rw [cone_simplex];exact head_simplex _ _

lemma q_core (A : Contraction s) (u : x ∈ graded (shape Z) h n)
    (v : s.eps x = 0) (b : B) (bs : List B) :
    (C.initial A).q (C.stack x (simplex (b::bs))) =
    sign _ n (C.stack (C.localH A b x) (d B (simplex (b::bs))) -
      C.h0 A (C.stack x (d B (simplex (b::bs))))) := by
  let y := simplex (b::bs)
  have e := C.local_equation A b u
  rw [v,zero_smul,sub_zero] at e
  have t : C.stack (X.d (C.localH A b x)) y + C.stack (C.localH A b (X.d x)) y =
      C.stack x y := by rw [←AddMonoidHom.add_apply,←map_add,e]
  change C.stack x y - (C.extendMatrix X).d (C.h0 A (C.stack x y)) -
    C.h0 A ((C.extendMatrix X).d (C.stack x y)) = _
  unfold y at *
  rw [h0_formula,C.stack_d X (C.local_degree A b u),C.stack_d X u,map_add,
    h0_formula,sign_natural,sign_succ,map_sub,eq_sub_of_add_eq t]
  abel

end Coords
end HaefligerThurston.Wall.Tuples
