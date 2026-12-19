import WallTensorBoundary

/-! The actual right differential over A(F × G) and its square. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples.Tensor
open Finsupp HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
variable {F G I J : Type} [Monoid F] [Monoid G] {n m k p : ℕ}
    {V : Type} [AddCommGroup V] {h : I → ℕ} {l : J → ℕ}


variable {x : Col I F} {y : Col J G} {a : Normal F} {b : Normal G}

variable (X : Matrix (shape F) h) (Y : Matrix (shape G) l)

lemma boundary_single (i : I) (ha : a ∈ level F n) (y : Col J G) :
    differential X Y (merge l (single i a) y) =
      merge l (X.d (single i a)) y + sign _ (h i+n) (merge l (single i a) (Y.d y)) := by
  induction y using Finsupp.induction with
  | zero => simp
  | single_add j b _ _ _ ih =>
    rw [map_add,map_add,ih,boundary_pair X Y i j ha,map_add,map_add Y.d,map_add,map_add,
      add_add_add_comm]

def against (l : J → ℕ) (y : Col J G) :
    Col I F →+ Col (I × J) (F × G) := (AddMonoidHom.eval y).comp (merge l)

theorem boundary (a : x ∈ graded (shape F) h n) (y : Col J G) :
    differential X Y (merge l x y) =
      merge l (X.d x) y + sign _ n (merge l x (Y.d y)) := by
  change ((differential X Y).comp (against l y)) x =
    ((against l y).comp X.d + (sign _ n).comp (against (I:=I) (F:=F) l (Y.d y))) x
  apply column_eq
  intro i hi
  obtain ⟨t,e⟩ := degree_entry a _ hi
  have g := boundary_single X Y i e y
  rw [Nat.add_sub_of_le t] at g
  exact g

lemma square_row (i : I) (j : J) :
    differential X Y (row X Y (i,j)) = 0 := by
  dsimp only [row]
  rw [map_add,sign_natural,boundary X Y (X.homogeneous i),
    boundary X Y (node_grade F h i),node_d,node_d,show X.d (X.row i) = 0 from X.flat i,
    show Y.d (Y.row j) = 0 from Y.flat j,map_zero,AddMonoidHom.zero_apply,map_zero,map_zero,add_zero,zero_add]
  by_cases e : h i = 0
  · simp [zero_row X e]
  have t : ∀ z : Col (I × J) (F × G), sign _ (h i) z = -sign _ (h i-1) z := by
    intro z
    have r := sign_succ (h i-1) z
    rwa [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr e)] at r
  rw [t,add_neg_cancel]

def matrix : Matrix (shape (F × G)) (ht h l) where
  row := row X Y
  small := rows_low X Y
  homogeneous := rows_grade X Y
  flat t := square_row X Y t.1 t.2

end HaefligerThurston.Wall.Tuples.Tensor
