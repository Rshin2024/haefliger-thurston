import BridgeRight

/-! Reading off the prescribed leading terms in the old filtration. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples.Bridge
open Finsupp hiding some
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Tensor Relative
variable {G I J : Type} [Group G] {h : I → ℕ} {l : J → ℕ}
    {p q n m k r : ℕ} {X : Matrix (shape G) h} {Y : Matrix (shape G) l}
    {x : Col I G} {y : Col J G} {z : Col (I × J) G}

variable {w : Col (I × Option J) G}


lemma col_ground (i : I) (J : Type) (u : Normal G) :
    col i (ground J u) = prior J (single i u) := by rw [ground_val,col_single,prior_single]

lemma col_suspend (h : I → ℕ) (i : I) (y : Col J G) :
    col i (suspend y) = sign _ (h i) (target h (col i y)) := by
  induction y using Finsupp.induction with
  | zero => simp
  | single_add j v _ _ _ ih =>
    rw [map_add,map_add,ih,map_add (col i),map_add (target h),map_add (sign _ _),
      suspend_val,col_single,col_single,target_single,sign_twice]

variable (X : Matrix (shape G) h) {a : Mark Y} (A : Contraction a)

def change : Extension X l where
  bulk := (localData A).whole X (j:=none) rfl
  keep := (localData A).whole_commutes X (j:=none) rfl

lemma leading (i : I) (j : J) :
    (change X A).bulk.d (target h (node G (i,j))) - col i (boundary Y (some j)) ∈
      low (Normal G) (old h) (h i) := by
  have u := ((localData A).whole_valid X (j:=none) rfl 0).prior (i,some j)
  rw [node,target_single,sign_natural,Matrix.d,total_basis]
  have w := sign_mem (h i) u
  rw [map_sub,front] at w
  dsimp only at w
  rw [sign_twice] at w
  exact w

lemma compare_lead (i : I) (j : J) :
    (change X A).compare (node G (i,j)) - single i (entry Y j) ∈
      low (Normal G) h (h i) := by
  have w := back_old (leading X A i j)
  rw [map_sub,boundary,map_sub,col_ground,col_suspend h,map_sub,old_old,sign_natural,
    old_new,map_zero,sub_zero] at w
  exact w

lemma difference_lead (i : I) (j : J) :
    (change X A).matrix.row (i,j) - front h Y (i,j) ∈
      low (Normal G) (old h) (h i) := by
  have w := forth_old (leading X A i j)
  rw [map_sub,boundary,map_sub,col_ground,col_suspend h,map_sub,new_old,sign_natural,
    new_new,zero_sub] at w
  have t := AddSubgroup.neg_mem _ w
  rw [sub_neg_eq_add,neg_add] at t
  rw [sub_eq_add_neg]
  exact t

end HaefligerThurston.Wall.Tuples.Bridge
