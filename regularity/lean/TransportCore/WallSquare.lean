import TransportCore.WallDifferential

/-! The square vanishes, with the sign of the final product
accounted for by the parity on the last empty column. -/
noncomputable section
namespace FiniteOrderTools.Wall
open Finsupp
variable {A : Type} [Ring A] {I : Type}

namespace Basis
variable {D : DGA A} (B : Basis I D)

lemma front_neg (x : A) (v : Bar I A) :
    B.front (-x) v = -B.front x v :=
  (DFunLike.congr_fun (map_neg B.forward x) v)

lemma diff_front_slot (x y : A) (h : D.e y = 0) (v : Bar I A) :
    B.diff (B.front x (B.put y v)) =
      -B.front (D.d x) (B.put y v) + B.front (D.s x) (B.diff (B.put y v)) := by
  rw [front_put,h,zero_smul,sub_zero,diff_put _ (show D.e (x*y) = 0 by rw [map_mul,h,mul_zero]),
    D.Leibniz,map_mul D.s,map_add B.put,AddMonoidHom.add_apply,
    diff_put _ h,front_put,h,zero_smul,sub_zero,map_sub,map_sub,map_neg,
    front_put,front_put,D.kills,D.even,h,zero_smul,zero_smul,sub_zero,sub_zero,front_multiply]
  abel

lemma diff_front (x : A) (v : Bar I A) :
    B.diff (B.front x v) = -B.front (D.d x) v + B.front (D.s x) (B.diff v) := by
  induction v using B.induction_bar with
  | zero => simp
  | add _ _ ih ik => simp only [map_add,ih,ik];abel
  | step i l a _ => exact B.diff_front_slot _ _ (B.reduced i) _
  | unit y =>
    rw [front_empty,diff_empty,D.Leibniz,D.degree,D.involutive,neg_mul,
      map_add,map_neg,diff_empty,front_empty,front_empty,D.involutive]

lemma differential_sq (z : Bar I A) : B.diff (B.diff z) = 0 := by
  induction z using B.induction_bar with
  | unit y => rw [diff_empty,diff_empty,D.square,map_zero]
  | zero => simp
  | add _ _ ih ik => simp only [map_add,ih,ik,add_zero]
  | step i l a ih =>
    have s : D.e (D.s (B.gen i)) = 0 := by rw [D.even,B.reduced]
    rw [diff_slot,map_sub,map_sub,map_neg,diff_put _ (D.kills _),
      diff_put _ s,diff_front,ih,D.square,D.degree,D.involutive,
      map_zero B.put,AddMonoidHom.zero_apply,map_neg B.put,AddMonoidHom.neg_apply,
      map_zero,front_neg]
    abel

end Basis
end FiniteOrderTools.Wall
