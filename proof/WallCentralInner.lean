import WallCentralStop

/-! Degreewise linear operations on free columns. -/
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

def byDegree (h : I → ℕ) (f : ℕ → Col I G →+ V) : Col I G →+ V :=
  liftAddHom (fun i => collect (fun r => (f (h i+r)).comp (singleAddHom i)))

lemma byDegree_val (f : ℕ → Col I G →+ V) (a : z ∈ graded (shape G) h n) :
    byDegree h f z = f n z := by
  apply column_eq
  intro i hi
  obtain ⟨e,u⟩ := degree_entry a i hi
  rw [byDegree,liftAddHom_apply_single,collect_degree _ u,Nat.add_sub_of_le e]
  rfl

lemma graded_all {W : AddSubgroup (Col I G)}
    (e : ∀ n, ∀ z ∈ graded (shape G) h n, z ∈ W) (z : Col I G) : z ∈ W := by
  change (AddMonoidHom.id _) z ∈ W
  apply column_mem
  intro i _
  change single i (z i) ∈ W
  generalize z i = a
  induction a using normal_induction with
  | zero => simp
  | neg _ ih => rw [single_neg];exact W.neg_mem ih
  | add _ _ ih ik => rw [single_add];exact W.add_mem ih ik
  | init u us => exact e _ _ (single_degree _ _ rfl (gen_degree u us))

lemma image_all {W : AddSubgroup (Col I G)} (h : I → ℕ)
    (e : ∀ n, ∀ z ∈ graded (shape G) h n, z ∈ image C.project I → z ∈ W) :
    image C.project I ≤ W := by
  apply C.generates h
  intro k x a y
  induction y using normal_induction with
  | zero => simp
  | neg _ ih => rw [map_neg];exact W.neg_mem ih
  | add _ _ ih ik => rw [map_add];exact W.add_mem ih ik
  | init u us => exact e _ _ (C.stack_grade a (gen_degree u us)) (C.projected_stack _ _)

lemma step_grade (A : Contraction s) (a : z ∈ graded (shape G) h n) (k : ℕ) :
    (C.initial A).step k z ∈ graded (shape G) h n := by
  induction k with
  | zero => exact a
  | succ k ih =>
    let x := (C.initial A).step k z
    rw [Retreat.step_succ,Retreat.q_value]
    apply AddSubgroup.sub_mem
    · exact AddSubgroup.sub_mem _ ih ((C.extendMatrix X).grade (C.h0_grade A ih))
    · change C.h0 A ((C.extendMatrix X).d x) ∈ graded (shape G) h n
      cases n with
      | zero =>
        rw [Matrix.d,total_bottom (C.extendMatrix X).small ih,map_zero]
        exact AddSubgroup.zero_mem _
      | succ n => exact C.h0_grade A ((C.extendMatrix X).grade ih)

def inner (A : Contraction s) :=
  byDegree h (fun n => (C.initial A).walk (n+1))

lemma inner_val (A : Contraction s) (a : z ∈ graded (shape G) h n) :
    C.inner A z = (C.initial A).walk (n+1) z := byDegree_val _ a

lemma inner_grade (A : Contraction s) (a : z ∈ graded (shape G) h n) :
    C.inner A z ∈ graded (shape G) h (n+1) := by
  rw [inner_val _ _ a]
  suffices u : ∀ k, (C.initial A).walk k z ∈ graded (shape G) h (n+1) from u _
  intro k
  induction k with
  | zero => rw [Retreat.walk_zero];exact AddSubgroup.zero_mem _
  | succ k ih =>
    rw [Retreat.walk_succ]
    exact AddSubgroup.add_mem _ ih (C.h0_grade A (C.step_grade A a k))

end Coords
end HaefligerThurston.Wall.Tuples
