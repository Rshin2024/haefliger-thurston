import WallOneStep

/-! An augmented contraction on the whole resolution, with a single
additive operation across all chain degrees. -/
noncomputable section
namespace HaefligerThurston.Wall
open Finsupp HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Tuples Tuples.Tensor
variable {G I : Type} [Monoid G] {h : I → ℕ} {n m p k r v t M : ℕ}
    {X : Matrix (shape G) h} {x : Col I G}
namespace Mark
variable (a : Mark X) (u : X.Filler)


def reduce : Col I G →+ Col I G where
  toFun x := x - a.eps x • a.base
  map_zero' := by simp
  map_add' v w := by rw [map_add,add_smul];abel

lemma reduce_val (x : Col I G) : a.reduce x = x - a.eps x • a.base := rfl

lemma reduce_base : a.reduce a.base = 0 := by
  rw [reduce_val,a.base_eps,one_zsmul,sub_self]

lemma eps_reduce (x : Col I G) : a.eps (a.reduce x) = 0 := by
  rw [reduce_val,map_sub,map_zsmul,a.base_eps,zsmul_eq_mul,Int.cast_id,mul_one,sub_self]

lemma reduce_gr (e : x ∈ graded (shape G) h 0) : a.reduce x ∈ graded (shape G) h 0 :=
  AddSubgroup.sub_mem _ e (AddSubgroup.zsmul_mem _ a.base_gr _)

def partialH : ℕ → Col I G →+ Col I G
  | 0 => (u.value 0).comp a.reduce
  | n+1 => (u.value (n+1)).comp (AddMonoidHom.id _ - (partialH n).comp X.d)

lemma low_val (x : Col I G) : a.partialH u 0 x = u.value 0 (a.reduce x) := by rw [partialH];rfl

lemma higher_val (n : ℕ) (x : Col I G) :
    a.partialH u (n+1) x = u.value (n+1) (x - a.partialH u n (X.d x)) := by rw [partialH];rfl

lemma deg_partial (e : x ∈ graded (shape G) h n) :
    a.partialH u n x ∈ graded (shape G) h (n+1) := by
  induction n generalizing x with
  | zero => rw [low_val];exact u.fits _ _ (a.reduce_gr e)
  | succ n ih =>
    rw [higher_val]
    exact u.fits _ _ (AddSubgroup.sub_mem _ e (ih (X.grade e)))

lemma base_partial (e : x ∈ graded (shape G) h 0) :
    X.d (a.partialH u 0 x) = a.reduce x := by
  rw [low_val]
  exact u.fills _ _ (a.reduce_gr e)
    (total_bottom X.small (a.reduce_gr e)) (a.reduced.mpr (a.eps_reduce _))

lemma upper_partial (e : x ∈ graded (shape G) h (n+1)) :
    X.d (a.partialH u (n+1) x) + a.partialH u n (X.d x) = x := by
  have w : x - a.partialH u n (X.d x) ∈ graded (shape G) h (n+1) :=
    AddSubgroup.sub_mem _ e (a.deg_partial u (n:=n) (X.grade e))
  have t : X.d (a.partialH u n (X.d x)) = X.d x := by
    induction n generalizing x with
    | zero => rw [a.base_partial u (X.grade e),reduce_val,a.eps_d,zero_smul,sub_zero]
    | succ n _ =>
      rw [higher_val,Matrix.square,map_zero,sub_zero]
      exact u.fills _ _ (X.grade e) (X.square _) (a.reduced.mpr (a.eps_d _))
  rw [higher_val,u.fills _ _ w (by rw [map_sub,t,sub_self])
    (a.reduced.mpr (a.eps_positive w)),sub_add_cancel]

end Mark
end HaefligerThurston.Wall
