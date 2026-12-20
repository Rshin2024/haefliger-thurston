import TransportCore.WallAction

/-! The bar construction is a right differential graded module. -/
noncomputable section
namespace FiniteOrderTools.Wall
open Finsupp
variable {A : Type} [Ring A] {I : Type}

namespace Basis
variable {D : DGA A} (B : Basis I D)

lemma flip_post (v : Bar I A) (x : A) :
    B.flip (post x v) = post (D.s x) (B.flip v) := by
  induction v using B.induction_bar with
  | unit y => rw [post_empty,flip_empty,flip_empty,post_empty,map_mul D.s]
  | zero => simp
  | add _ _ ih ik => simp only [map_add,ih,ik]
  | step _ _ _ ih => rw [post_put,flip_put,ih,flip_put,map_neg,post_put]

lemma flip_front (x : A) (v : Bar I A) :
    B.flip (B.front x v) = B.front (D.s x) (B.flip v) := by
  induction v using B.induction_bar with
  | unit y => rw [front_empty,flip_empty,flip_empty,front_empty,map_mul D.s]
  | zero => simp
  | add _ _ ih ik => simp only [map_add,ih,ik]
  | step i _ _ _ =>
    rw [front_gen,flip_put,map_mul D.s,flip_put,map_neg,front_put,D.even,B.reduced,zero_smul,sub_zero]

lemma flip_flip (v : Bar I A) : B.flip (B.flip v) = v := by
  induction v using B.induction_bar with
  | unit y => rw [flip_empty,flip_empty,D.involutive]
  | zero => simp
  | add _ _ ih ik => simp only [map_add,ih,ik]
  | step _ _ _ ih => rw [flip_put,map_neg,flip_put,D.involutive,ih,neg_neg]

lemma aug_flip (v : Bar I A) : B.aug (B.flip v) = B.aug v := by
  induction v using B.induction_bar with
  | unit y => rw [flip_empty,aug_empty,aug_empty,D.even]
  | zero => simp
  | add _ _ ih ik => simp only [map_add,ih,ik]
  | step _ _ _ _ => rw [flip_put,map_neg,aug_put,neg_zero,aug_put]

lemma aug_post (v : Bar I A) (x : A) : B.aug (post x v) = B.aug v * D.e x := by
  induction v using B.induction_bar with
  | unit y => rw [post_empty,aug_empty,aug_empty,map_mul D.e]
  | zero => simp
  | add _ _ ih ik => simp only [map_add,ih,ik,add_mul]
  | step _ _ _ _ => rw [post_put,aug_put,aug_put,zero_mul]

lemma diff_flip (v : Bar I A) : B.diff (B.flip v) = -B.flip (B.diff v) := by
  induction v using B.induction_bar with
  | unit y => rw [flip_empty,diff_empty,diff_empty,flip_empty,D.degree,map_neg]
  | zero => simp
  | add _ _ ih ik => simp only [map_add,ih,ik];abel
  | step i _ _ ih =>
    have he : D.e (D.s (B.gen i)) = 0 := (D.even _).trans (B.reduced i)
    rw [flip_put,map_neg,diff_put _ he,D.degree,D.involutive,map_neg B.put,
      AddMonoidHom.neg_apply,ih,diff_slot,map_sub B.flip,map_sub B.flip,map_neg B.flip,
      flip_put,flip_put,flip_front,D.involutive,map_neg]

theorem diff_post (v : Bar I A) (x : A) :
    B.diff (post x v) = post x (B.diff v) + post (D.d x) (B.flip v) := by
  induction v using B.induction_bar with
  | unit y => rw [post_empty,diff_empty,D.Leibniz,diff_empty,flip_empty,post_empty,post_empty,map_add]
  | zero => simp
  | add _ _ ih ik => simp only [map_add,ih,ik];abel
  | step i _ _ ih =>
    rw [post_put,diff_put _ (B.reduced i),ih,diff_slot,flip_put,
      map_sub (post x),map_sub (post x),map_neg (post x),map_neg (post (D.d x)),
      post_put,post_put,post_put,post_front,map_add]
    abel

end Basis
end FiniteOrderTools.Wall
