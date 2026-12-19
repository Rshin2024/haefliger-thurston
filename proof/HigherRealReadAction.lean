import HigherRealPackAction

/-! The effect of an ordinary coordinate on each extracted coefficient.
The first-copy shift is present in every slot. -/

noncomputable section
namespace HaefligerThurston.Pinned.Pack
open Module MvPolynomial Universal
open scoped TensorProduct

variable {R J A : Type} [CommRing A] [DecidableEq R]
    (τ : Option J → Aˣ) (κ : Direction R J)

def delta : Coord R J → B R J A
  | (none,_) => 0
  | (some c,a) => X (c,a)

lemma space_C (c : Option J) (r : A) (w : P R J A) :
    space τ c (C r) w = r • w := by
  rw [show space (R:=R) τ c (C r) = algebraMap A _ r from AlgHom.commutes _ _,
    Module.algebraMap_end_apply]

lemma space_time (c : Option J) (w : P R J A) :
    space τ c (X none) w = (τ c : A) • w := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add _ _ h k => rw [map_add,h,k,smul_add]
  | tmul p v =>
    cases c with
    | none =>
      rw [space_none,atTime,aeval_X,Koszul.op_const,TensorProduct.smul_tmul']
    | some c =>
      rw [space_some,Ops.L_t,Module.algebraMap_end_apply,
        ←TensorProduct.smul_tmul,TensorProduct.smul_tmul']

lemma read_space_x (c : Option J) (a : R) (w : P R J A) :
    read κ (A:=A) (space τ c (X (some a)) w) =
      C (delta (c,a)) * read κ (A:=A) w - pderiv (c,a) (read κ (A:=A) w) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add _ _ h k => rw [map_add,map_add,h,k,map_add,mul_add,map_add,add_sub_add_comm]
  | tmul p v =>
    cases c with
    | none =>
      rw [space_none,atTime,aeval_X,Koszul.op_X,read_pair,read_pair,pderiv_mul,
        d_readEta,d_readBase_anchor,delta,map_zero,zero_mul,map_neg]
      ring
    | some c =>
      rw [space_some,Ops.L_x,Ops.Y,Ops.leftY,LinearMap.sub_apply,Op.M_apply,Op.D_apply,
        read_pair,read_pair,pderiv_mul,d_readEta_other,d_readBase,
        map_sub,map_mul,readBase_X]
      rw [y,readVar,delta]
      ring

lemma read_shift [Algebra ℚ A] (s : R → A) (c : Option J) (a : R) (w : P R J A) :
    read κ (A:=A) (space τ c (X (some a) + C (s a)) w) =
      Ordered.mulX (C (s a) + delta (c,a)) (c,a) (read κ (A:=A) w) := by
  rw [map_add,LinearMap.add_apply,space_C,map_add,read_space_x,map_smul,
    Ordered.mulX_apply,map_add,Algebra.smul_def,
    IsScalarTower.algebraMap_apply A (B R J A) (H R J A),algebraMap_eq,algebraMap_eq]
  ring

lemma read_symbol_mul (c : Option J) (a : R) (w : P R J A) :
    read κ (A:=A) (symbol (c,a)*w) = X (c,a) * read κ (A:=A) w := by
  rw [map_mul,read_symbol]

end HaefligerThurston.Pinned.Pack
