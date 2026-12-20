import TransportCore.WallAppend

/-! The integral bar contraction with no assumption of acyclicity. -/
noncomputable section
namespace FiniteOrderTools.Wall
open Finsupp
variable {A : Type} [Ring A] {I : Type}

namespace Basis
variable {D : DGA A} (B : Basis I D)

lemma move_front (x : A) (v : Bar I A) :
    B.front x (B.append v) - B.append (B.front (D.s x) v) =
      B.aug v • B.put x (base I A) := by
  induction v using B.induction_bar with
  | zero => simp
  | add _ _ ih ik =>
    rw [map_add,map_add,map_add,map_add,map_add,add_smul,←ih,←ik]
    abel
  | unit y =>
    rw [front_empty,D.involutive,append_empty,append_empty,map_neg,front_put,aug_empty]
    abel
  | step i l a _ =>
    rw [append_gen,front_gen,append_put,map_neg,front_put,
      map_mul D.s,D.involutive,D.even,B.reduced,zero_smul,sub_zero,
      aug_put,zero_smul,sub_self]

lemma diff_base : B.diff (base I A) = 0 := by rw [base,diff_empty,D.d_one,map_zero]

lemma contract_empty (x : A) : B.diff (B.append (empty I x)) + B.append (B.diff (empty I x)) =
    empty I x - B.aug (empty I x) • base I A := by
  rw [append_empty,diff_empty,append_empty,map_neg,diff_put_all,diff_base,map_zero,aug_empty]
  change -(-_ - 0 - B.front (D.s x) (empty I 1) + _) + _ = _
  rw [B.front_empty,D.involutive,mul_one]
  abel

theorem contract (v : Bar I A) :
    B.diff (B.append v) + B.append (B.diff v) = v - B.aug v • base I A := by
  induction v using B.induction_bar with
  | zero => simp
  | add _ _ ih ik =>
    simp only [map_add,add_smul]
    rw [add_add_add_comm,ih,ik,sub_add_sub_comm]
  | unit a => exact B.contract_empty a
  | step i l y ih =>
    let v : Bar I A := single l y
    let a := B.gen i
    have e : D.e (D.s a) = 0 := (D.even a).trans (B.reduced i)
    have h : B.put a (B.diff (B.append v)) =
        B.put a v - B.aug v • B.put a (base I A) - B.put a (B.append (B.diff v)) := by
      rw [←map_zsmul,←map_sub,←map_sub,←eq_sub_of_add_eq ih]
    change B.diff (B.append (B.put a v)) + B.append (B.diff (B.put a v)) = _
    rw [append_put,map_neg,diff_put _ e,D.degree,map_neg B.put,AddMonoidHom.neg_apply,
      D.involutive,diff_put _ (B.reduced i),map_sub B.append,map_sub B.append,
      map_neg B.append,append_put,append_put,D.involutive,aug_put,zero_smul,sub_zero]
    rw [h,←B.move_front]
    unfold a v
    abel

end Basis
end FiniteOrderTools.Wall
