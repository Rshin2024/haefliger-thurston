import TransportCore.WallSlots

/-! Left multiplication on the first slot, twisted by the parity
on the column without a bar input. -/
noncomputable section
namespace FiniteOrderTools.Wall
open Finsupp
variable {A : Type} [Ring A] {I : Type}


namespace Basis
variable {D : DGA A} (B : Basis I D)

def frontCol (x : A) : List I → A →+ Bar I A
  | [] => (empty I).comp (AddMonoidHom.mulLeft (D.s x))
  | i::l => (B.put (x*B.gen i)).comp (singleAddHom l)

def front (x : A) := Finsupp.liftAddHom (B.frontCol x)

lemma front_atom (x : A) (l : List I) (y : A) :
    B.front x (single l y) = B.frontCol x l y := Finsupp.liftAddHom_apply_single _ _ _

lemma front_empty (x y : A) : B.front x (empty I y) = empty I (D.s x * y) :=
  B.front_atom x [] y

lemma front_cons (x : A) (i : I) (l : List I) (y : A) :
    B.front x (single (i::l) y) = B.put (x*B.gen i) (single l y) :=
  B.front_atom x (i::l) y

lemma front_gen (x : A) (i : I) (v : Bar I A) :
    B.front x (B.put (B.gen i) v) = B.put (x*B.gen i) v := by
  rw [B.put_gen]
  induction v using Finsupp.induction with
  | zero => simp
  | single_add l a z _ _ ih => rw [map_add,map_add,map_add,ih,prefix_one,B.front_cons]

lemma front_put (x y : A) (v : Bar I A) :
    B.front x (B.put y v) = B.put (x*y) v - D.e y • B.put x v := by
  induction y using B.induction with
  | zero => simp
  | one => simp [B.put_one]
  | gen i => rw [B.front_gen,B.reduced,zero_smul,sub_zero]
  | neg _ ih => simp only [map_neg,mul_neg,AddMonoidHom.neg_apply,neg_smul,ih];abel
  | add _ _ ih ik =>
    simp only [map_add,mul_add,AddMonoidHom.add_apply,add_smul,ih,ik]
    abel

lemma front_multiply (x y : A) (v : Bar I A) :
    B.front x (B.front y v) = B.front (x*y) v := by
  induction v using B.induction_bar with
  | unit a => rw [front_empty,front_empty,front_empty,map_mul D.s,mul_assoc]
  | zero => simp
  | add _ _ ih ik => simp only [map_add,ih,ik]
  | step i l a _ =>
    rw [front_gen,front_put,front_gen,map_mul D.e,B.reduced,mul_zero,zero_smul,sub_zero,mul_assoc]

lemma front_one (a : Bar I A) : B.front 1 a = a := by
  induction a using B.induction_bar with
  | unit y => rw [front_empty,map_one,one_mul]
  | zero => simp
  | add _ _ ih ik => rw [map_add,ih,ik]
  | step i l a _ => rw [front_gen,one_mul]

def forward : A →+ Bar I A →+ Bar I A where
  toFun := B.front
  map_zero' := by
    apply AddMonoidHom.ext
    intro z
    rw [AddMonoidHom.zero_apply]
    induction z using B.induction_bar with
    | unit y => rw [front_empty,map_zero,zero_mul,map_zero]
    | zero => simp
    | add _ _ ih ik => rw [map_add,ih,ik,add_zero]
    | step i l a _ => rw [front_gen,zero_mul,map_zero,AddMonoidHom.zero_apply]
  map_add' x y := by
    apply AddMonoidHom.ext
    intro z
    rw [AddMonoidHom.add_apply]
    induction z using B.induction_bar with
    | unit a => rw [front_empty,front_empty,front_empty,map_add,add_mul,map_add]
    | zero => simp
    | add _ _ ih ik => simp only [map_add,ih,ik];abel
    | step i l a _ => rw [front_gen,front_gen,front_gen,add_mul,map_add,AddMonoidHom.add_apply]

end Basis
end FiniteOrderTools.Wall
