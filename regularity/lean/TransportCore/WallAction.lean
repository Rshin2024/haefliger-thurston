import TransportCore.WallContract

/-! The genuine right coefficient action and the parity on the bar module. -/
noncomputable section
namespace FiniteOrderTools.Wall
open Finsupp
variable {A : Type} [Ring A] {I : Type}

namespace Basis
variable {D : DGA A} (B : Basis I D)

def post (a : A) : Bar I A →+ Bar I A :=
  Finsupp.liftAddHom (fun l => (singleAddHom l).comp (AddMonoidHom.mulRight a))

lemma post_atom (a : A) (l : List I) (y : A) : post a (single l y) = single l (y*a) :=
  Finsupp.liftAddHom_apply_single _ _ _

lemma post_empty (a b : A) : post b (empty I a) = empty I (a*b) := post_atom b [] a

lemma post_one (v : Bar I A) : post 1 v = v := by
  induction v using Finsupp.induction with
  | zero => simp
  | single_add l y _ _ _ ih => rw [map_add,post_atom,mul_one,ih]

lemma post_post (a b : A) (v : Bar I A) : post b (post a v) = post (a*b) v := by
  induction v using Finsupp.induction with
  | zero => simp
  | single_add l y _ _ _ ih => rw [map_add,map_add,map_add,post_atom,post_atom,post_atom,ih,mul_assoc]

def action : A →+ Bar I A →+ Bar I A where
  toFun a := post a
  map_zero' := by
    apply AddMonoidHom.ext
    intro v
    rw [AddMonoidHom.zero_apply]
    induction v using Finsupp.induction with
    | zero => simp
    | single_add _ _ _ _ _ ih => rw [map_add,post_atom,mul_zero,single_zero,ih,zero_add]
  map_add' a b := by
    apply AddMonoidHom.ext
    intro v
    rw [AddMonoidHom.add_apply]
    induction v using Finsupp.induction with
    | zero => simp
    | single_add _ _ _ _ _ ih =>
      simp only [map_add,post_atom,mul_add,single_add,ih]
      abel

lemma post_put (a b : A) (v : Bar I A) : post a (B.put b v) = B.put b (post a v) := by
  induction b using B.induction with
  | zero => simp
  | one => simp [B.put_one]
  | neg _ ih => simp only [map_neg,AddMonoidHom.neg_apply,ih]
  | add _ _ ih ik => simp only [map_add,AddMonoidHom.add_apply,ih,ik]
  | gen i =>
    rw [B.put_gen]
    induction v using Finsupp.induction with
    | zero => simp
    | single_add l y _ _ _ ih =>
      simp only [map_add,prefix_one,post_atom,ih]

lemma post_front (a b : A) (v : Bar I A) : post a (B.front b v) = B.front b (post a v) := by
  induction v using B.induction_bar with
  | zero => simp
  | unit y => rw [front_empty,post_empty,post_empty,front_empty,mul_assoc]
  | add _ _ ih ik => simp only [map_add,ih,ik]
  | step i l y _ => rw [front_gen,post_put,post_put,front_gen]

def flipCol : List I → A →+ Bar I A
  | [] => (empty I).comp D.s.toAddMonoidHom
  | i::l => -(B.put (D.s (B.gen i))).comp (flipCol l)

def flip : Bar I A →+ Bar I A := Finsupp.liftAddHom B.flipCol

lemma flip_atom (l : List I) (a : A) : B.flip (single l a) = B.flipCol l a :=
  Finsupp.liftAddHom_apply_single _ _ _

lemma flip_empty (a : A) : B.flip (empty I a) = empty I (D.s a) := B.flip_atom [] a


lemma flip_gen (i : I) (v : Bar I A) :
    B.flip (B.put (B.gen i) v) = -B.put (D.s (B.gen i)) (B.flip v) := by
  rw [B.put_gen]
  induction v using Finsupp.induction with
  | zero => simp
  | single_add l y _ _ _ ih =>
    rw [map_add,prefix_one,map_add,ih,map_add B.flip,map_add,neg_add,flip_atom,flip_atom]
    rfl

lemma flip_put (x : A) (v : Bar I A) :
    B.flip (B.put x v) = -B.put (D.s x) (B.flip v) := by
  induction x using B.induction with
  | zero => simp
  | one => rw [put_one,map_one D.s,AddMonoidHom.zero_apply,put_one,AddMonoidHom.zero_apply,
      neg_zero,map_zero]
  | gen i => exact B.flip_gen _ _
  | neg _ ih => simp only [map_neg,AddMonoidHom.neg_apply,ih]
  | add _ _ ih ik => simp only [map_add,AddMonoidHom.add_apply,ih,ik];abel

end Basis
end FiniteOrderTools.Wall
