import TransportCore.WallAlgebra
import Mathlib.Algebra.Group.Submonoid.BigOperators

/-! The free right bar module and its slot constructors. -/
noncomputable section
namespace FiniteOrderTools.Wall
open Finsupp
variable {A : Type} [Ring A] {I : Type}


abbrev Bar (I A : Type) [Ring A] := List I →₀ A

def empty (I : Type) : A →+ Bar I A := singleAddHom []

def prefixSlot (i : I) : Bar I A →+ Bar I A :=
  Finsupp.liftAddHom (fun l => singleAddHom (i::l))

lemma prefix_one (i : I) (l : List I) (x : A) :
    prefixSlot i (single l x) = single (i::l) x :=
  Finsupp.liftAddHom_apply_single _ _ _

variable {D : DGA A} (B : Basis I D)

namespace Basis
lemma induction {P : A → Prop} (one : P 1) (gen : ∀ i, P (B.gen i))
    (zero : P 0) (add : ∀ a b, P a → P b → P (a+b))
    (neg : ∀ a, P a → P (-a)) (a : A) : P a := by
  let S : AddSubgroup A := {
    carrier := {x | P x}
    add_mem' := fun {a b} => add a b
    neg_mem' := fun {a} => neg a
    zero_mem' := zero }
  have s : D.center a ∈ S := by
    rw [←B.recover]
    exact sum_mem (fun i _ => S.zsmul_mem (gen i) _)
  have t := S.add_mem s (S.zsmul_mem (show (1:A) ∈ S from one) (D.e a))
  rw [D.center_eq,sub_add_cancel] at t
  exact t

def put : A →+ Bar I A →+ Bar I A :=
  (Finsupp.linearCombination ℤ (fun i : I => prefixSlot (A:=A) i)).toAddMonoidHom.comp B.coeff

lemma put_gen (i : I) : B.put (B.gen i) = prefixSlot i := by
  rw [put,AddMonoidHom.comp_apply,B.proj,LinearMap.toAddMonoidHom_coe,
    Finsupp.linearCombination_single]
  exact one_smul ℤ _

lemma put_one : B.put 1 = 0 := by
  rw [put,AddMonoidHom.comp_apply,B.coeff_one,map_zero]

lemma put_center (a : A) : B.put (D.center a) = B.put a := by
  rw [D.center_eq,map_sub,map_zsmul,B.put_one,smul_zero]
  exact sub_zero (B.put a)

theorem induction_bar {P : Bar I A → Prop}
    (unit : ∀ a, P (empty I a))
    (step : ∀ (i : I) l a, P (single l a) →
      P (B.put (B.gen i) (single l a)))
    (zero : P 0) (add : ∀ a b, P a → P b → P (a+b)) (z : Bar I A) : P z := by
  have e (l : List I) (a : A) : P (single l a) := by
    induction l with
    | nil => exact unit a
    | cons i l ih => simpa only [B.put_gen,prefix_one] using step i l a ih
  induction z using Finsupp.induction with
  | zero => exact zero
  | single_add l a _ _ _ ih => exact add _ _ (e l a) ih

end Basis
end FiniteOrderTools.Wall
