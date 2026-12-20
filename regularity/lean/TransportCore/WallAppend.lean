import TransportCore.WallSquare

/-! The augmented bar contraction obtained by appending the final
coefficient and leaving a unit in the last column. -/
noncomputable section
namespace FiniteOrderTools.Wall
open Finsupp
variable {A : Type} [Ring A] {I : Type}

namespace Basis
variable {D : DGA A} (B : Basis I D)

def augCol : List I → A →+ ℤ
  | [] => D.e.toAddMonoidHom
  | _::_ => 0

def aug (_B : Basis I D) : Bar I A →+ ℤ := Finsupp.liftAddHom (augCol (D:=D))

lemma aug_empty (x : A) : B.aug (empty I x) = D.e x :=
  Finsupp.liftAddHom_apply_single _ [] x

lemma aug_intro (i : I) (v : Bar I A) : B.aug (B.put (B.gen i) v) = 0 := by
  rw [B.put_gen]
  induction v using Finsupp.induction with
  | zero => simp
  | single_add l a _ _ _ ih =>
    rw [map_add,prefix_one,map_add,ih,add_zero]
    exact Finsupp.liftAddHom_apply_single (augCol (D:=D)) (i::l) a

lemma aug_put (x : A) (v : Bar I A) : B.aug (B.put x v) = 0 := by
  induction x using B.induction with
  | one => simp [put_one]
  | gen i => exact B.aug_intro i v
  | zero => simp
  | neg _ ih => simp only [map_neg,AddMonoidHom.neg_apply,ih,neg_zero]
  | add _ _ ih ik => simp only [map_add,AddMonoidHom.add_apply,ih,ik,add_zero]

lemma aug_front (x : A) (v : Bar I A) : B.aug (B.front x v) = D.e x * B.aug v := by
  induction v using B.induction_bar with
  | unit a => rw [B.front_empty,aug_empty,aug_empty,map_mul D.e,D.even]
  | step _ _ _ _ => rw [front_gen,aug_put,aug_put,mul_zero]
  | zero => simp
  | add _ _ ih ik => rw [map_add,map_add,ih,ik,map_add,mul_add]

lemma aug_diff (v : Bar I A) : B.aug (B.diff v) = 0 := by
  induction v using B.induction_bar with
  | unit a => rw [diff_empty,aug_empty,D.kills]
  | step _ _ _ _ =>
    rw [diff_slot,map_sub,map_sub,map_neg,aug_put,aug_put,aug_front,D.even,B.reduced]
    simp
  | zero => simp
  | add _ _ ih ik => rw [map_add,map_add,ih,ik,add_zero]

def base (I : Type) (A : Type) [Ring A] : Bar I A := empty I 1

def appendCol : List I → A →+ Bar I A
  | [] => -((AddMonoidHom.eval (base I A)).comp B.put)
  | i::l => -(B.put (D.s (B.gen i))).comp (appendCol l)

def append : Bar I A →+ Bar I A := Finsupp.liftAddHom B.appendCol

lemma append_atom (l : List I) (a : A) :
    B.append (single l a) = B.appendCol l a := Finsupp.liftAddHom_apply_single _ _ _

lemma append_empty (a : A) : B.append (empty I a) = -B.put a (base I A) :=
  B.append_atom [] a

lemma append_gen (i : I) (v : Bar I A) :
    B.append (B.put (B.gen i) v) = -B.put (D.s (B.gen i)) (B.append v) := by
  rw [B.put_gen]
  induction v using Finsupp.induction with
  | zero => simp
  | single_add l y _ _ _ ih =>
    rw [map_add,prefix_one,map_add,ih,map_add B.append,map_add,neg_add,append_atom,append_atom]
    rfl

lemma append_put (x : A) (v : Bar I A) :
    B.append (B.put x v) = -B.put (D.s x) (B.append v) := by
  induction x using B.induction with
  | zero => simp
  | one => rw [put_one,map_one D.s,AddMonoidHom.zero_apply,put_one,AddMonoidHom.zero_apply,
      neg_zero,map_zero]
  | gen i => exact B.append_gen _ _
  | neg _ ih => simp only [map_neg,AddMonoidHom.neg_apply,ih]
  | add _ _ ih ik => simp only [map_add,AddMonoidHom.add_apply,ih,ik];abel

end Basis
end FiniteOrderTools.Wall
