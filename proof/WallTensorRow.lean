import WallMergeAction

/-! The row of a tensor generator after extension along shuffle. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples.Tensor
open Finsupp HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
variable {F G I J : Type} [Monoid F] [Monoid G] {n m k p : ℕ}
    {V : Type} [AddCommGroup V] {h : I → ℕ} {l : J → ℕ}


variable {x : Col I F} {y : Col J G} {a : Normal F} {b : Normal G}

variable (X : Matrix (shape F) h) (Y : Matrix (shape G) l)


def node (F : Type) [Monoid F] (i : I) : Col I F := single i 1

lemma node_grade (F : Type) [Monoid F] (h : I → ℕ) (i : I) :
    node F i ∈ graded (shape F) h (h i) :=
  single_degree _ _ rfl (shape F).unit

lemma act_node (i : I) (a : Normal F) : act a (node F i) = single i a := by
  rw [node,act_single,one_mul]

lemma node_d (i : I) : X.d (node F i) = X.row i := total_basis _ _ _ _

lemma zero_row {i : I} (u : h i = 0) : X.row i = 0 :=
  low_zero (u ▸ X.small i : X.row i ∈ low _ _ 0)

lemma pair_unit (F G : Type) [Monoid F] [Monoid G] :
    pair (1:Normal F) (1:Normal G) = (1:Normal (F × G)) := by
  change pair (simplex [1]) (simplex [1]) = _
  rw [single_pair,induced_simplex]
  rfl

lemma merge_node (l : J → ℕ) (i : I) (j : J) :
    merge l (node F i) (node G j) = node (F × G) (i,j) := by
  rw [node,node,merge_atom _ i j (shape F).unit,pair_unit,mul_zero,sign_zero];rfl

def row (t : I × J) :=
  merge l (X.row t.1) (node G t.2) + sign _ (h t.1) (merge l (node F t.1) (Y.row t.2))

lemma rows_grade : Weights (shape (F × G)) (ht h l) (row X Y) := by
  rintro ⟨i,j⟩
  change _ ∈ graded _ _ (h i+l j-1)
  apply AddSubgroup.add_mem
  · by_cases e : h i = 0
    · rw [zero_row X e,map_zero,AddMonoidHom.zero_apply];exact AddSubgroup.zero_mem _
    · rw [show h i+l j-1=h i-1+l j by omega]
      exact merge_grade (X.homogeneous i) (node_grade _ _ _)
  · apply sign_mem
    by_cases e : l j = 0
    · rw [zero_row Y e,map_zero];exact AddSubgroup.zero_mem _
    · rw [show h i+l j-1=h i+(l j-1) by omega]
      exact merge_grade (node_grade _ _ _) (Y.homogeneous j)

lemma rows_low : Decreases (ht h l) (row X Y) := by
  rintro ⟨i,j⟩
  by_cases u : h i + l j = 0
  · simp only [row,zero_row X (show h i = 0 by omega),zero_row Y (show l j = 0 by omega),
      map_zero,AddMonoidHom.zero_apply,zero_add]
    exact AddSubgroup.zero_mem _
  · have t := depth (rows_grade X Y (i,j))
    rw [Nat.sub_add_cancel (show 1 ≤ ht h l (i,j) by dsimp [ht]; omega)] at t
    exact t

def differential := total (ringData (F × G)) (ht h l) (row X Y)

end HaefligerThurston.Wall.Tuples.Tensor
