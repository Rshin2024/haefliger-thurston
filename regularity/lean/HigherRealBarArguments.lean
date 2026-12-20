import HigherRealBarMerge

/-! The group of normalized arguments, before choosing a support
stage. All substitutions use a single upper precision H. -/
noncomputable section
namespace HaefligerThurston.Evaluation.Slots.Arity
open Polynomial Hopf
attribute [local instance] Slots.coeffRing

structure Precision where
  base : ℝ
  pos : 0 < base
  d : ℕ
  positive : 0 < d
  H : ℕ

namespace Precision
variable (P : Precision) (ι : Type) [Fintype ι] [DecidableEq ι] {r j : ℕ}

abbrev Vector (ι : Type) [Fintype ι] [DecidableEq ι] (r : ℕ) :=
  ι → (A ι r)[X]

def relation (r : ℕ) : Setoid (Vector ι r) where
  r x y := Close (X : (A ι r)[X]) P.H x y
  iseqv := ⟨fun _ _ => Cong.refl _ _ _,fun h i => (h i).symm,
    fun h k i => (h i).trans (k i)⟩

def Arg (r : ℕ) := Quotient (P.relation ι r)

variable {ι}

def arg (x : Vector ι r) : P.Arg ι r := Quotient.mk _ x
def pick (x : P.Arg ι r) : Vector ι r := Quotient.out x

lemma arg_pick (x : P.Arg ι r) : P.arg (P.pick x) = x := Quotient.out_eq x

lemma same {x y : Vector ι r} :
    P.arg x = P.arg y ↔ Close (X : (A ι r)[X]) P.H x y :=
  ⟨Quotient.exact,fun h => @Quotient.sound _ (P.relation ι r) x y h⟩

lemma pick_arg (x : Vector ι r) :
    Close (X : (A ι r)[X]) P.H (P.pick (P.arg x)) x :=
  (P.same).mp (P.arg_pick _)

def multiply (x y : P.Arg ι r) : P.Arg ι r :=
  P.arg (combine (ι:=ι) (r:=r) P.pos P.d P.H (P.pick x) (P.pick y))

lemma multiply_arg (x y : Vector ι r) :
    P.multiply (P.arg x) (P.arg y) = P.arg (combine (ι:=ι) (r:=r) P.pos P.d P.H x y) :=
  P.same.mpr (Close.insert (Poly.flat (D ι r)) (X^P.d) (cut ι r P.pos)
    (P.pick_arg x) (P.pick_arg y) (terms P.H))

lemma multiply_assoc (x y z : P.Arg ι r) :
    P.multiply (P.multiply x y) z = P.multiply x (P.multiply y z) := by
  rw [←P.arg_pick x,←P.arg_pick y,←P.arg_pick z]
  rw [multiply_arg,multiply_arg,multiply_arg,multiply_arg]
  exact P.same.mpr (associative (ι:=ι) (r:=r) P.pos P.positive P.H _ _ _)

lemma multiply_zero (x : P.Arg ι r) : P.multiply (P.arg 0) x = x := by
  rw [←P.arg_pick x,multiply_arg]
  have e := insert_on_line (Poly.poly (D ι r)) (X^P.d) (cut ι r P.pos)
    (P.pick x) 0 1 (terms P.H)
  rw [zero_smul,one_smul,zero_add,one_smul] at e
  exact congrArg P.arg e

lemma multiply_zero_right (x : P.Arg ι r) : P.multiply x (P.arg 0) = x := by
  rw [←P.arg_pick x,multiply_arg]
  have e := insert_on_line (Poly.poly (D ι r)) (X^P.d) (cut ι r P.pos)
    (P.pick x) 1 0 (terms P.H)
  rw [zero_smul,one_smul,add_zero,one_smul] at e
  exact congrArg P.arg e

lemma multiply_inverse (x : P.Arg ι r) : P.multiply (P.arg (-P.pick x)) x = P.arg 0 := by
  have e := insert_on_line (Poly.poly (D ι r)) (X^P.d) (cut ι r P.pos)
    (P.pick x) (-1) 1 (terms P.H)
  rw [neg_one_smul,one_smul,neg_add_cancel,zero_smul] at e
  conv_lhs => arg 3;rw [←P.arg_pick x]
  rw [multiply_arg]
  exact congrArg P.arg e

instance : Group (P.Arg ι r) where
  mul := P.multiply
  one := P.arg 0
  inv x := P.arg (-P.pick x)
  mul_assoc := P.multiply_assoc
  one_mul := P.multiply_zero
  mul_one := P.multiply_zero_right
  inv_mul_cancel := P.multiply_inverse

lemma arg_mul (x y : Vector ι r) :
    P.arg x * P.arg y = P.arg (combine (ι:=ι) (r:=r) P.pos P.d P.H x y) := P.multiply_arg _ _

def tuple (j : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (a : Fin j) : P.Arg ι j :=
  P.arg (raw ι a)

def vars (x : Fin j → P.Arg ι r) : Substitution ι j r :=
  fun a => P.pick (x a.1) a.2

lemma vars_close (x : Fin j → Vector ι r) :
    Close (X : (A ι r)[X]) P.H (P.vars (P.arg ∘ x)) (fun a => x a.1 a.2) :=
  fun a => P.pick_arg (x a.1) a.2

end Precision
end HaefligerThurston.Evaluation.Slots.Arity
