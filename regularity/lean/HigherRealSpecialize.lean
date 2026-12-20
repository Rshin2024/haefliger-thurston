import HigherRealReadAction

/-! Applying normal symbols to a differential module intertwines each
ordinary positive-current component, including the translated anchor. -/

noncomputable section
namespace HaefligerThurston.Pinned.Universal
open Module MvPolynomial Laurent Pack

variable {R J Y : Type} [Fintype J] [DecidableEq R] [DecidableEq J]
    [AddCommGroup Y] [Module ℚ Y]

namespace System
variable (W : System R J Y)

def assign (c : Option J) : Option R → End ℚ Y
  | none => W.T c
  | some a => W.X (c,a)

omit [Fintype J] in
lemma assign_comm (c : Option J) (a b : Option R) :
    Commute (W.assign c a) (W.assign c b) := by
  cases a <;> cases b
  · exact Commute.refl _
  · exact (W.XT _ _).symm
  · exact W.XT _ _
  · exact W.XX _ _

def poly (c : Option J) : Scalar R ℚ →ₐ[ℚ] End ℚ Y :=
  evaluate (W.assign c) (W.assign_comm c)

omit [Fintype J] in
lemma poly_X (c : Option J) (a : Option R) : W.poly c (MvPolynomial.X a) = W.assign c a :=
  evaluate_X _ _ _

omit [Fintype J] in
lemma poly_C (c : Option J) (t : ℚ) (y : Y) : W.poly c (C t) y = t • y := by
  rw [show W.poly c (C t) = algebraMap ℚ (End ℚ Y) t from AlgHom.commutes _ _,
    Module.algebraMap_end_apply]

abbrev Raw (R J : Type) [Fintype J] := P R J (Scalars R J)

variable (κ : Direction R J)

omit [DecidableEq J] [DecidableEq R] in
lemma loc (c : Option J) (a : R) :
    C (location R J a) + delta (c,a) = position (c,a) := by
  cases c
  · rw [delta,add_zero];rfl
  · rfl

omit [DecidableEq R] [DecidableEq J] in
lemma scale (c : Option J) (v : Symbol R J) :
    (tau R J c : Scalars R J) • v = C (time R c : Base R J) * v := by
  rw [Algebra.smul_def,IsScalarTower.algebraMap_apply (Scalars R J) (Base R J) (Symbol R J)]
  rfl

lemma evaluate_variable (c : Option J) (j : Option R) (y : Y) (v : Raw R J) :
    W.eval y (Pack.read κ (A:=Scalars R J) (space (tau R J) c
      (Positive.substitute (location R J) (MvPolynomial.X j)) v)) =
    W.poly c (MvPolynomial.X j) (W.eval y (Pack.read κ (A:=Scalars R J) v)) := by
  rw [Positive.substitute_apply,map_X,Positive.shift,aeval_X,poly_X]
  cases j with
  | none =>
    rw [space_time,map_smul,scale,W.eval_T]
    rfl
  | some a =>
    rw [read_shift,loc,W.eval_X]
    rfl

lemma evaluate_space (c : Option J) (q : Scalar R ℚ) (y : Y) (v : Raw R J) :
    W.eval y (Pack.read κ (A:=Scalars R J) (space (tau R J) c
      (Positive.substitute (location R J) q) v)) =
    W.poly c q (W.eval y (Pack.read κ (A:=Scalars R J) v)) := by
  induction q using MvPolynomial.induction_on generalizing v with
  | C r =>
    have he : Positive.substitute (location R J) (C r) =
        C (algebraMap ℚ (Scalars R J) r) := by
      rw [Positive.substitute_apply,map_C,Positive.shift,aeval_C,algebraMap_eq]
    rw [he,space_C,map_smul,IsScalarTower.algebraMap_smul,map_smul,poly_C]
  | add p q hp hq =>
    rw [map_add,map_add,LinearMap.add_apply,map_add,map_add,hp,hq,map_add,LinearMap.add_apply]
  | mul_X p j hp =>
    rw [map_mul,map_mul,End.mul_apply,hp,W.evaluate_variable,map_mul,End.mul_apply]

lemma evaluate_symbol (c : Option J) (a : R) (y : Y) (v : Raw R J) :
    W.eval y (Pack.read κ (A:=Scalars R J) (symbol (c,a)*v)) =
      W.D (c,a) (W.eval y (Pack.read κ (A:=Scalars R J) v)) := by
  rw [read_symbol_mul,W.eval_D]

end System
end HaefligerThurston.Pinned.Universal
