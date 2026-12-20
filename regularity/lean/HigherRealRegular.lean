import HigherRealWeylSystem

/-! The regular module in normal-order coordinates. Evaluation into
any system intertwines all the left operators, hence composes by the
usual differential substitution law. -/

noncomputable section
namespace HaefligerThurston.Pinned.Universal
open Module MvPolynomial

variable {R J : Type} [Fintype J] [DecidableEq R] [DecidableEq J]

section Abstract
variable {B I : Type} [CommRing B] [Algebra ℚ B]

def multiply : B →ₐ[ℚ] End ℚ (MvPolynomial I B) :=
  (Algebra.lmul ℚ _).comp (rational (B:=B) (D:=MvPolynomial I B) C)

def create (i : I) : End ℚ (MvPolynomial I B) := LinearMap.mulLeft ℚ (X i)

lemma multiply_apply (b : B) (p : MvPolynomial I B) : multiply b p = C b * p := rfl

lemma create_apply (i : I) (p : MvPolynomial I B) : create i p = X i * p := rfl

def shifts (I : Type) (t : Bˣ) : (End ℚ (MvPolynomial I B))ˣ :=
  Units.map multiply.toMonoidHom t

lemma mulX_C (i : I) (x t : B) :
    Commute (Ordered.mulX x i) (multiply t) := by
  apply LinearMap.ext
  intro p
  simp only [End.mul_apply,multiply_apply,Ordered.mulX_apply,pderiv_C_mul]
  ring

lemma derivative_X [DecidableEq I] (x : B) (i j : I) :
    create i * Ordered.mulX x j - Ordered.mulX x j * create i =
      (if i=j then 1 else 0) := by
  apply LinearMap.ext
  intro p
  simp only [LinearMap.sub_apply,End.mul_apply,Ordered.mulX_apply,create_apply,pderiv_mul]
  by_cases h : i=j
  · subst i;rw [pderiv_X_self,ite_eq_left rfl,End.one_apply];ring
  · rw [pderiv_X_of_ne h,ite_eq_right h,LinearMap.zero_apply];ring

lemma rational_C (r : ℚ) (b : B) :
    r • (C b : MvPolynomial I B) = C (r • b) :=
  (map_smul (rational (B:=B) (D:=MvPolynomial I B) C) r b).symm

def regularOf (x : Coord R J → B) (t : Option J → Bˣ) :
    System R J (MvPolynomial (Coord R J) B) where
  X i := Ordered.mulX (x i) i
  D := create
  T c := shifts _ (t c)
  XX i j := by
    apply LinearMap.ext
    intro p
    simp only [End.mul_apply,Ordered.mulX_apply,map_sub,pderiv_C_mul]
    rw [partial_comm i j]
    ring
  DD i j := LinearMap.ext fun p => mul_left_comm (X i) (X j) p
  TT c d := LinearMap.ext fun p => mul_left_comm (C (t c : B)) (C (t d : B)) p
  XT i c := mulX_C i (x i) (t c)
  DT i c := LinearMap.ext fun p => mul_left_comm (X i) (C (t c : B)) p
  DX i j := derivative_X _ _ _

end Abstract

def regular (R J : Type) [Fintype J] [DecidableEq R] [DecidableEq J] :
    System R J (Symbol R J) :=
  regularOf (B:=Base R J) position (time R)

lemma regular_position (j : Coord R J) (p : Symbol R J) :
    (regular R J).coeff (position j) p = C (position j) * p - pderiv j p := by
  rw [System.coeff_position];rfl

lemma regular_time (c : Option J) (p : Symbol R J) :
    (regular R J).coeff (time R c) p = C (time R c : Base R J) * p := by
  rw [System.coeff_time];rfl

lemma regular_inv (c : Option J) (p : Symbol R J) :
    (regular R J).coeff (↑(time R c)⁻¹) p = C (↑(time R c)⁻¹ : Base R J) * p := by
  rw [System.coeff_inverse];rfl

lemma regular_C (b a : Base R J) : (regular R J).coeff b (C a) = C (b*a) := by
  induction b using generate generalizing a with
  | hq r =>
    rw [AlgHom.commutes,Module.algebraMap_end_apply,←Algebra.smul_def,rational_C]
  | ha b c h k => rw [map_add,LinearMap.add_apply,h,k,add_mul,map_add]
  | hm b c h k => rw [map_mul,End.mul_apply,k,h,mul_assoc]
  | hx i => simp [regular_position]
  | ht c => rw [regular_time,map_mul]
  | hi c => rw [regular_inv,map_mul]

lemma regular_eval (p : Symbol R J) : (regular R J).eval 1 p = p := by
  induction p using MvPolynomial.induction_on with
  | C b =>
    rw [System.eval_C,show (1 : Symbol R J) = C (1:Base R J) from (map_one _).symm,
      regular_C,mul_one]
  | add p q hp hq => rw [map_add,hp,hq]
  | mul_X p i hp => rw [mul_comm,System.eval_D,hp];rfl

namespace System
variable {Y : Type} [AddCommGroup Y] [Module ℚ Y] (W : System R J Y)

lemma intertwine (y : Y) (b : Base R J) (p : Symbol R J) :
    W.eval y ((regular R J).coeff b p) = W.coeff b (W.eval y p) := by
  induction b using generate generalizing p with
  | hq r => rw [AlgHom.commutes,AlgHom.commutes,Module.algebraMap_end_apply,
      Module.algebraMap_end_apply,map_smul]
  | ha b c h k =>
    rw [map_add,map_add,LinearMap.add_apply,LinearMap.add_apply,map_add,h,k]
  | hm b c h k => rw [map_mul,map_mul,End.mul_apply,End.mul_apply,h,k]
  | hx i =>
    rw [coeff_position,coeff_position]
    exact W.eval_X _ _ _
  | ht c => rw [regular_time,W.eval_T,coeff_time]
  | hi c => rw [regular_inv,W.eval_inv,coeff_inverse]

lemma compose (y : Y) (x p : Symbol R J) :
    W.eval y ((regular R J).eval x p) = W.eval (W.eval y x) p :=
  Ordered.natural (regular R J).cell W.cell (W.eval y) (W.intertwine y)
    (fun j q => W.eval_D y q j) x p

end System
end HaefligerThurston.Pinned.Universal
