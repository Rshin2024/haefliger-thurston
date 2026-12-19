import WallCentralEquation

/-! The induced central kernel admits a global additive contraction.
The graded section is exact and projection is a right module map
over the change-of-coefficient homomorphism. -/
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


def π (s : Mark X) : Comparison (SplitColumns.complex h (C.extendMatrix X))
    (HaefligerThurston.Refinement.Tuples.complex B) where
  f := C.ontoBase s
  commute z := (C.onto_d s z).symm

def homotopy (A : Contraction s) := Retreat.carry (C.stops X) (C.inner A)

lemma kernel_equation (A : Contraction s) (u : C.ontoBase s z = 0) :
    C.ontoBase s (C.homotopy A z) = 0 ∧
    (C.extendMatrix X).d (C.homotopy A z) + C.homotopy A ((C.extendMatrix X).d z) = z :=
  Retreat.carry_kernel (C.stops X) (π:=C.π s) (C.projection_off s)
    (h:=C.inner A) (fun x _ _ => C.inner_zero A x) (fun _ t e => C.inner_contract A t e) u

lemma kernel_stays (A : Contraction s) (z : Col I G) :
    C.ontoBase s (C.homotopy A z) = 0 := by
  rw [homotopy,Retreat.carry_apply,map_add,inner_zero,add_zero]
  exact Retreat.projects_zero (C.stops X) (π:=C.π s) (C.projection_off s) z

theorem homotopy_grade (A : Contraction s) (u : z ∈ graded (shape G) h n) :
    C.homotopy A z ∈ graded (shape G) h (n+1) := by
  have e := stop_grade _ _ _ (C.closed X) u
  rw [homotopy,Retreat.carry_apply,Retreat.homotopy_eq _ e,Retreat.retract_eq _ e]
  exact AddSubgroup.add_mem _ (walk_up _ _ _ (C.closed X) u _)
    (C.inner_grade A (step_up _ _ _ (C.closed X) u _))

end Coords
end HaefligerThurston.Wall.Tuples
