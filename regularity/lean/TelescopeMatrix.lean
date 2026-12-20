import TelescopeData

/-! The full cone differential squares to zero, including all signs. -/
noncomputable section
namespace HaefligerThurston.Telescope
open Wall Paths Refinement Finsupp
variable {A M I J K : Type} [Ring A] [AddCommGroup M] {D : DGA A}
    {L : Shape D} {h : I → ℕ} {l : J → ℕ} {n m r : ℕ}
    {X : Matrix L h} {Y : Matrix L l} {x : I →₀ A} {v : I →₀ M}
namespace Ladder
variable (S : Ladder L)

def boundary := total D S.degree S.row

lemma ordinary (n : ℕ) (x : S.basis n →₀ A) :
    S.boundary (S.includeAt n x) = S.includeAt n ((S.matrix n).d x) := by
  apply column_eq (S.boundary.comp (S.includeAt n)) ((S.includeAt n).comp (S.matrix n).d)
  intro i _
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,boundary,includeAt,place_one,
    total_single,Matrix.d,total_single,map_add,place_one,place_right]
  rfl

lemma shifted (n : ℕ) (x : S.basis (n+1) →₀ A) :
    S.boundary (S.suspend n x) = S.includeAt (n+1) x -
      S.includeAt n ((S.arrow n).apply x) - S.suspend n ((S.matrix (n+1)).d x) := by
  refine column_eq (z:=x) (S.boundary.comp (S.suspend n))
    (S.includeAt (n+1) - (S.includeAt n).comp (S.arrow n).apply -
      (S.suspend n).comp (S.matrix (n+1)).d) ?_
  intro i _
  simp only [AddMonoidHom.comp_apply,AddMonoidHom.sub_apply,suspend,includeAt,boundary,
    place_one,total_single,degree,sign_succ,row,map_sub,act_single,one_mul,Arrow.apply_col,
    Matrix.d,map_add,place_right,single_neg]
  abel

lemma at_basis (i : S.Index) : S.boundary (single i 1) = S.row i :=
  total_basis _ _ _ _

lemma row_cycle (n : ℕ) (i : S.basis n) : (S.matrix n).d ((S.matrix n).row i) = 0 :=
  (S.matrix n).flat _

lemma square_basis (i : S.Index) : S.boundary (S.row i) = 0 := by
  cases i with
  | level n i =>
    rw [row,ordinary,row_cycle,map_zero]
  | shift n i =>
    rw [row,map_sub,map_sub,at_basis,ordinary,shifted,row_cycle,
      (S.arrow n).chain,map_zero,sub_zero,row,Arrow.apply,sub_self]

def totalMatrix : Matrix L S.degree where
  row := S.row
  small := S.small
  homogeneous := S.homogeneous
  flat := S.square_basis

end Ladder
end HaefligerThurston.Telescope
