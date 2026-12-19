import WallTensorRow

/-! The two signs incurred in moving the coefficient past a tensor
boundary on a generator. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples.Tensor
open Finsupp HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
variable {F G I J : Type} [Monoid F] [Monoid G] {n m k p : ℕ}
    {V : Type} [AddCommGroup V] {h : I → ℕ} {l : J → ℕ}


variable {x : Col I F} {y : Col J G} {a : Normal F} {b : Normal G}

variable (X : Matrix (shape F) h) (Y : Matrix (shape G) l)

lemma cross (j n i : ℕ) (v : V) :
    sign V ((j+1)*n) (sign V i (sign V (j*n) v)) = sign V (i+n) v := by
  rw [Nat.succ_mul,add_comm _ n,Grading.sign_compose,sign_commute _ i,sign_twice,
    sign_commute,Grading.sign_compose]

lemma process (i : I) (j : J) (ha : a ∈ level F n) (b : Normal G) :
    sign _ (l j*n) (act (pair a b) (row X Y (i,j))) =
      merge l (act a (X.row i)) (single j b) +
        sign _ (h i+n) (merge l (single i a) (act b (Y.row j))) := by
  dsimp only [row]
  rw [map_add,sign_natural,merge_act _ _ ha (node_grade G l j),act_node,map_add,sign_twice]
  by_cases e : l j = 0
  · simp [zero_row Y e]
  rw [merge_act _ _ ha (Y.homogeneous j),act_node]
  have t := cross (l j-1) n (h i) (merge l (single i a) (act b (Y.row j)))
  rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr e)] at t
  rw [t]

end HaefligerThurston.Wall.Tuples.Tensor
