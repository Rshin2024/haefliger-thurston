import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.Abel

/-! A unital augmented integral differential graded algebra in parity form. -/
noncomputable section
namespace HaefligerThurston.Wall
open Finsupp
variable {A : Type} [Ring A] {I : Type}


structure DGA (A : Type) [Ring A] where
  d : A →+ A
  s : A →+* A
  e : A →+* ℤ
  involutive : ∀ x, s (s x) = x
  degree : ∀ x, d (s x) = - s (d x)
  Leibniz : ∀ x y, d (x*y) = d x * y + s x * d y
  square : ∀ x, d (d x) = 0
  even : ∀ x, e (s x) = e x
  kills : ∀ x, e (d x) = 0

namespace DGA
variable (D : DGA A)

attribute [simp] involutive square even kills

lemma d_one : D.d 1 = 0 := by
  have e := D.Leibniz 1 1
  rw [one_mul,map_one D.s,mul_one,one_mul] at e
  exact add_left_cancel (show D.d 1 + D.d 1 = D.d 1 + 0 by rw [add_zero];exact e.symm)

def center : A →+ A where
  toFun x := x - D.e x • (1:A)
  map_zero' := by simp
  map_add' x y := by rw [map_add,add_smul];abel

lemma center_eq (x : A) : D.center x = x - D.e x • (1:A) := rfl

@[simp] lemma center_one : D.center 1 = 0 := by rw [center_eq,map_one,one_zsmul,sub_self]

@[simp] lemma e_center (x : A) : D.e (D.center x) = 0 := by
  rw [center_eq,map_sub,map_zsmul,map_one,zsmul_eq_mul,Int.cast_id,mul_one,sub_self]

lemma centered {x : A} (h : D.e x = 0) : D.center x = x := by
  rw [center_eq,h,zero_smul,sub_zero]

lemma center_d (x : A) : D.center (D.d x) = D.d x := D.centered (D.kills _)

lemma d_center (x : A) : D.d (D.center x) = D.d x := by
  rw [center_eq,map_sub,map_zsmul,D.d_one,smul_zero,sub_zero]

lemma s_center (x : A) : D.s (D.center x) = D.center (D.s x) := by
  simp only [center_eq,map_sub,map_zsmul,map_one,even]

end DGA

/-- A basis of the augmentation ideal with coefficient extraction
defined on the full algebra, killing the unit. -/
structure Basis (I : Type) (D : DGA A) where
  gen : I → A
  coeff : A →+ (I →₀ ℤ)
  proj : ∀ i, coeff (gen i) = single i 1
  reduced : ∀ i, D.e (gen i) = 0
  coeff_one : coeff 1 = 0
  recover : ∀ a, (coeff a).sum (fun i m => m • gen i) = D.center a

end HaefligerThurston.Wall
