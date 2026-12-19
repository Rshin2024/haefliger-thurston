import WallLayers

/-! Differential of the fiber resolution, before adding any horizontal
terms from the old module. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples
open Finsupp HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples Tensor
variable {G B I J : Type} [Monoid G] [Monoid B]
    {h : I → ℕ} {l : J → ℕ} {n m r k q p : ℕ}
    {X : Matrix (shape G) l} {Y : Matrix (shape B) h}
    {φ : Map (shape G) (shape B)}

namespace Relative
variable {U V : Type} [AddCommGroup U] [AddCommGroup V]
    {x : Col (I × J) G} {z : Col J G} {y : Col I B} {i : I} {j : J}
    (b : Relative φ X)


def front (h : I → ℕ) (X : Matrix (shape G) l) (a : I × J) : Col (I × J) G :=
  sign _ (h a.1) (col a.1 (X.row a.2))

def d0 (h : I → ℕ) (X : Matrix (shape G) l) :=
  total (ringData G) (ht h l) (front h X)

lemma front_decrease (h : I → ℕ) (X : Matrix (shape G) l) :
    Decreases (ht h l) (front h X) := by
  rintro ⟨i,j⟩
  exact sign_mem _ (col_low h i (X.small j))

lemma front_weight (h : I → ℕ) (X : Matrix (shape G) l) :
    Weights (shape G) (ht h l) (front h X) := by
  rintro ⟨i,j⟩
  dsimp only [ht,front]
  by_cases a : l j = 0
  · rw [zero_row X a,map_zero,map_zero];exact AddSubgroup.zero_mem _
  rw [show h i+l j-1=h i+(l j-1) by omega]
  exact sign_mem _ (col_grade h i (X.homogeneous j))

lemma d0_col (h : I → ℕ) (X : Matrix (shape G) l) (i : I) (z : Col J G) :
    d0 h X (col i z) = sign _ (h i) (col i (X.d z)) := by
  induction z using Finsupp.induction with
  | zero => simp
  | single_add j v z _ _ ih =>
    rw [map_add,map_add,ih,map_add X.d,map_add,map_add]
    congr 1
    rw [col_single,d0,total_single,Matrix.d,total_single]
    dsimp only [front,ht]
    rw [Grading.sign_compose,sign_column,sign_natural,act_col,map_add,col_single,map_add]

lemma d0_front (h : I → ℕ) (X : Matrix (shape G) l) (a : I × J) :
    d0 h X (front h X a) = 0 := by
  rw [front,sign_natural,d0_col,show X.d (X.row a.2) = 0 from X.flat _,map_zero,map_zero,map_zero]

lemma d0_old (h : I → ℕ) (X : Matrix (shape G) l)
    (a : x ∈ low (Normal G) (old h) n) :
    d0 h X x ∈ low (Normal G) (old h) n := by
  apply column_mem
  rintro ⟨i,j⟩ u
  rw [←col_single,d0_col]
  exact sign_mem _ (col_old (show h i < n from low_iff.mp a _ u) _)

end Relative
end HaefligerThurston.Wall.Tuples
