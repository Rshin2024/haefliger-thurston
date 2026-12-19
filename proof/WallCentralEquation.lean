import WallCentralInner

/-! The inner operator contracts the kernel of the base projection
on the entire shuffle image. -/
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


lemma inner_zero (A : Contraction s) (z : Col I G) : C.ontoBase s (C.inner A z) = 0 := by
  rw [←AddMonoidHom.comp_apply]
  apply AddMonoidHom.mem_ker.mp
  apply graded_all (h:=h)
  intro n z a
  apply AddMonoidHom.mem_ker.mpr
  rw [AddMonoidHom.comp_apply,C.inner_val A a]
  suffices e : ∀ k, C.ontoBase s ((C.initial A).walk k z) = 0 from e _
  intro k
  induction k with
  | zero => rw [Retreat.walk_zero,map_zero]
  | succ k ih =>
    rw [Retreat.walk_succ,map_add,ih,zero_add]
    exact C.h0_zero A (C.step_grade A a k)

lemma inner_boundary (A : Contraction s) (u : z ∈ image C.project I)
    (a : z ∈ graded (shape G) h n) (e : C.ontoBase s z = 0) :
    C.inner A ((C.extendMatrix X).d z) =
      (C.initial A).walk (n+1) ((C.extendMatrix X).d z) := by
  cases n with
  | zero => rw [Matrix.d,total_bottom (C.extendMatrix X).small a,map_zero,map_zero]
  | succ n =>
    have v : C.ontoBase s ((C.extendMatrix X).d z) = 0 := by rw [C.onto_d,e,map_zero]
    have t : (C.extendMatrix X).d z ∈ graded (shape G) h n := (C.extendMatrix X).grade a
    rw [inner_val _ _ t,Retreat.walk_succ _ (n+1),
      initial_stops _ _ (C.closed X z u) t v,map_zero,add_zero]

lemma inner_contract_grade (A : Contraction s) (u : z ∈ image C.project I)
    (a : z ∈ graded (shape G) h n) (e : C.ontoBase s z = 0) :
    (C.extendMatrix X).d (C.inner A z) + C.inner A ((C.extendMatrix X).d z) = z := by
  rw [C.inner_val A a,C.inner_boundary A u a e]
  have t := (C.initial A).telescope (n+1) z
  rw [C.initial_stops A u a e,sub_zero] at t
  exact t

theorem inner_contract (A : Contraction s) (u : z ∈ image C.project I)
    (e : C.ontoBase s z = 0) :
    (C.extendMatrix X).d (C.inner A z) + C.inner A ((C.extendMatrix X).d z) = z := by
  let D := (C.extendMatrix X).d
  let T := D.comp (C.inner A) + (C.inner A).comp D - AddMonoidHom.id _
  have t : image C.project I ≤ (T.comp (C.reduce s)).ker := by
    apply C.image_all h
    intro n z a v
    apply AddMonoidHom.mem_ker.mpr
    exact sub_eq_zero.mpr
      (C.inner_contract_grade A (C.reduce_image s v) (C.reduce_grade s a) (C.reduce_killed s z))
  have w := AddMonoidHom.mem_ker.mp (t u)
  rw [AddMonoidHom.comp_apply,C.reduce_on s e] at w
  exact sub_eq_zero.mp w

end Coords
end HaefligerThurston.Wall.Tuples
