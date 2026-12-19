import WallTensorCross

/-! The two internal differentials after moving a coefficient past
the generator of the second factor. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples.Tensor
open Finsupp HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
variable {F G I J : Type} [Monoid F] [Monoid G] {n m k p : ℕ}
    {V : Type} [AddCommGroup V] {h : I → ℕ} {l : J → ℕ}


variable {x : Col I F} {y : Col J G} {a : Normal F} {b : Normal G}

variable (X : Matrix (shape F) h) (Y : Matrix (shape G) l)


lemma sign_column {S : Type} [AddCommGroup S] (i : I) (k : ℕ) (a : S) :
    single i (sign S k a) = sign _ k (single i a) := sign_natural _ (singleAddHom _) _

lemma da_sign (l : J → ℕ) (i : I) (j : J) (r : ℕ) (ha : a ∈ level F n) (b : Normal G) :
    sign _ (l j*n) (single (i,j) (sign _ (r+l j) (pair (d _ a) b))) =
      merge l (single i (sign _ r (d _ a))) (single j b) := by
  cases n with
  | zero => simp [d_bottom ha]
  | succ n =>
    rw [sign_column,sign_column,signed_first,merge_atom _ _ _ (d_level ha),Nat.mul_succ,
      Grading.sign_compose,Grading.sign_compose _ r (l j),sign_commute _ r (l j),
      sign_twice,sign_commute]

lemma db_sign (l : J → ℕ) (i : I) (j : J) (r : ℕ) (ha : a ∈ level F n) (b : Normal G) :
    sign _ (l j*n) (single (i,j) (sign _ (r+l j) (sign _ n (pair a (d _ b))))) =
      sign _ (r+n) (merge l (single i a) (single j (sign _ (l j) (d _ b)))) := by
  rw [sign_column,merge_atom _ _ _ ha,sign_natural _ (pair a),sign_column,
    Grading.sign_compose _ r (l j),Grading.sign_compose _ r n,
    sign_commute _ (l j) n,sign_commute _ (l j*n) r,
    sign_commute _ (l j*n) n,sign_commute _ (l j*n) (l j),sign_column,sign_commute _ (l j) (l j*n)]

theorem boundary_pair (i : I) (j : J) (ha : a ∈ level F n) (b : Normal G) :
    differential X Y (merge l (single i a) (single j b)) =
      merge l (X.d (single i a)) (single j b) +
      sign _ (h i+n) (merge l (single i a) (Y.d (single j b))) := by
  rw [merge_atom l i j ha,sign_natural,differential,total_single,map_add,
      process X Y i j ha]
  change sign _ (l j*n) (single (i,j) (sign _ (h i+l j) (d _ (pair a b)))) + _ = _
  rw [pair_leibniz ha,map_add,single_add,map_add,da_sign _ _ _ _ ha,db_sign _ _ _ _ ha,
    Matrix.d,Matrix.d,total_single,total_single,map_add,AddMonoidHom.add_apply,map_add,map_add,
    add_add_add_comm]
  rfl

end HaefligerThurston.Wall.Tuples.Tensor
