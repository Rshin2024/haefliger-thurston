import WallCentralVertical

/-! Pure stacks generate the coefficient image, and a bilinear
operator on them extends by Alexander–Whitney. -/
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


def applyCuts (f : Col I Z →+ Normal B →+ V) : Col I G →+ V :=
  liftAddHom (fun i => (aw (f.comp (singleAddHom i))).comp (induced C.split))

lemma cuts_one (f : Col I Z →+ Normal B →+ V) (i : I) (x : Normal G) :
    C.applyCuts f (single i x) = aw (f.comp (singleAddHom i)) (induced C.split x) :=
  liftAddHom_apply_single _ _ _

lemma cuts_stack (f : Col I Z →+ Normal B →+ V) (x : Col I Z) (y : Normal B) :
    C.applyCuts f (C.stack x y) = f x y := by
  induction x using Finsupp.induction with
  | zero => simp
  | single_add i a _ _ _ ih =>
    rw [map_add,AddMonoidHom.add_apply,map_add,ih,map_add,AddMonoidHom.add_apply,stack_one,
      cuts_one,induce_forth,retract]
    rfl

lemma generates (h : I → ℕ) {U : AddSubgroup (Col I G)}
    (e : ∀ n, ∀ x ∈ graded (shape Z) h n, ∀ y, C.stack x y ∈ U) :
    image C.project I ≤ U := by
  intro z hz
  change (AddMonoidHom.id _) z ∈ U
  apply column_mem
  intro i _
  change single i (z i) ∈ U
  have w := Projector.fixed_iff.mp (piece_value hz i)
  rw [←w,project,Projector.pull_val]
  apply Projector.weave_generates (.unit Z) (.unit B)
    (U.comap ((singleAddHom i).comp (induced C.split.symm)))
  intro a b
  change single i (induced C.split.symm (pair a b)) ∈ U
  rw [←C.stack_one]
  induction a using normal_induction with
  | zero => simp
  | neg _ ih => rw [single_neg,map_neg,AddMonoidHom.neg_apply];exact U.neg_mem ih
  | add _ _ ih ik => rw [single_add,map_add,AddMonoidHom.add_apply];exact U.add_mem ih ik
  | init z zs => exact e _ _ (single_degree _ _ rfl (gen_degree z zs)) _

lemma closed (X : Matrix (shape Z) h) : restricts h C.project (C.extendMatrix X) := by
  apply C.generates h (U:=(image C.project I).comap (C.extendMatrix X).d)
  intro n x a y
  change (C.extendMatrix X).d (C.stack x y) ∈ image C.project I
  rw [C.stack_d X a]
  exact AddSubgroup.add_mem _ (C.projected_stack _ _) (sign_mem _ (C.projected_stack _ _))

theorem stops (X : Matrix (shape Z) h) : (move h C.project (C.extendMatrix X) (C.closed X)).Stops := SplitColumns.stops _ _ _ (C.closed X)

end Coords
end HaefligerThurston.Wall.Tuples
