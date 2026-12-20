import TransportCore.WallFront

/-! Define the bar boundary before expanding any shuffles. -/
noncomputable section
namespace FiniteOrderTools.Wall
open Finsupp
variable {A : Type} [Ring A] {I : Type}

namespace Basis
variable {D : DGA A} (B : Basis I D)

def column : List I → (A →+ Bar I A)
  | [] => (empty I).comp D.d
  | i::l =>
      -(B.put (D.d (B.gen i))).comp (singleAddHom l)
      - (B.put (D.s (B.gen i))).comp (column l)
      - (B.front (D.s (B.gen i))).comp (singleAddHom l)

def diff : Bar I A →+ Bar I A := Finsupp.liftAddHom B.column

lemma diff_atom (l : List I) (a : A) :
    B.diff (single l a) = B.column l a := Finsupp.liftAddHom_apply_single _ _ _

lemma diff_empty (a : A) : B.diff (empty I a) = empty I (D.d a) :=
  B.diff_atom [] a

lemma diff_slot (i : I) (v : Bar I A) :
    B.diff (B.put (B.gen i) v) = -B.put (D.d (B.gen i)) v -
      B.put (D.s (B.gen i)) (B.diff v) - B.front (D.s (B.gen i)) v := by
  rw [B.put_gen]
  induction v using Finsupp.induction with
  | zero => simp
  | single_add l y _ _ _ ih =>
    simp only [map_add,prefix_one,B.diff_atom,ih]
    rw [column,AddMonoidHom.sub_apply,AddMonoidHom.sub_apply,AddMonoidHom.neg_apply,
      AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply]
    simp only [singleAddHom_apply]
    abel

lemma diff_put_all (x : A) (v : Bar I A) :
    B.diff (B.put x v) = -B.put (D.d x) v - B.put (D.s x) (B.diff v) -
      B.forward (D.s x) v + D.e x • v := by
  induction x using B.induction with
  | zero => simp
  | one =>
    rw [put_one,AddMonoidHom.zero_apply,map_zero,D.d_one,map_zero,AddMonoidHom.zero_apply,
      map_one D.s,put_one,AddMonoidHom.zero_apply,map_one D.e,one_zsmul]
    change _ = -0 - 0 - B.front 1 v + v
    rw [B.front_one]
    abel
  | gen i =>
    rw [B.reduced,zero_smul,add_zero];exact B.diff_slot i v
  | neg _ ih => simp only [map_neg,AddMonoidHom.neg_apply,neg_smul,ih];abel
  | add _ _ ih ik => simp only [map_add,AddMonoidHom.add_apply,add_smul,ih,ik];abel

lemma diff_put {x : A} (h : D.e x = 0) (v : Bar I A) :
    B.diff (B.put x v) = -B.put (D.d x) v - B.put (D.s x) (B.diff v) -
      B.front (D.s x) v := by
  rw [diff_put_all,h,zero_smul,add_zero];rfl

end Basis
end FiniteOrderTools.Wall
