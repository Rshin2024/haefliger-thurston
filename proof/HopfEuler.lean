import HopfPower
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Module.LinearMap.Rat

/-!
# Introduce a central parameter in an arbitrary associative algebra

The Euler derivation X·d/dX is injective on the positive words in
xX and yX. Evaluating at X=1 returns the original pair.
-/

noncomputable section
namespace HaefligerThurston.Hopf.Dynkin
open IsNilpotent
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type} [Ring A] [Algebra ℚ A]
  {x y z w : A} {n m k : ℕ}

open Polynomial

def tagged (x : A) : A[X] := C x * X

omit [Algebra ℚ A] in
lemma word_tagged (x y : A) (l : List Bool) :
    word (tagged x) (tagged y) l = C (word x y l) * X^l.length := by
  induction l with
  | nil => simp [word]
  | cons b l ih =>
    change letter (tagged x) (tagged y) b * word (tagged x) (tagged y) l =
      C (letter x y b * word x y l) * X^(l.length+1)
    have e : letter (tagged x) (tagged y) b = C (letter x y b) * X := by cases b <;> rfl
    rw [e,ih,map_mul,_root_.pow_succ',mul_assoc,← mul_assoc X,X_mul (p:=C (word x y l))]
    simp only [mul_assoc]

def eulerD (A : Type) [Ring A] [Algebra ℚ A] : Module.End ℚ A[X] :=
  (AddMonoidHom.mk' (fun p : A[X] => X * derivative p)
    (by intro p q; rw [derivative_add,mul_add])).toRatLinearMap

lemma eulerD_deriv : Leibniz (eulerD A) := by
  intro p q
  change X * derivative (p*q) = X * derivative p * q + p * (X * derivative q)
  rw [derivative_mul,mul_add,← mul_assoc,← mul_assoc X p, X_mul (p:=p),mul_assoc p]

lemma eulerD_tagged (x : A) : eulerD A (tagged x) = tagged x := by
  change X * derivative (C x * X) = C x * X
  rw [derivative_C_mul_X,X_mul]

lemma no_constant {p : A[X]} (h : p ∈ depth (tagged x) (tagged y) 1) : constantCoeff p = 0 := by
  induction h using Submodule.span_induction with
  | mem p h =>
    obtain ⟨l,hl,rfl⟩ := h
    rw [word_tagged,map_mul,map_pow,show constantCoeff (X : A[X]) = 0 from coeff_X_zero,zero_pow (by omega),mul_zero]
  | zero => exact map_zero _
  | add _ _ _ _ h k => rw [map_add,h,k,add_zero]
  | smul q _ _ h => rw [map_rat_smul,h,smul_zero]

lemma eulerD_injective {p : A[X]} (h : constantCoeff p = 0) (he : eulerD A p = 0) :
    p = 0 := by
  apply Polynomial.ext
  intro k
  rw [coeff_zero]
  cases k with
  | zero => exact h
  | succ k =>
    have e := congrArg (fun q : A[X] => q.coeff (k+1)) he
    change (X * derivative p).coeff (k+1) = (0 : A[X]).coeff (k+1) at e
    rw [coeff_X_mul,coeff_derivative,coeff_zero,← Nat.cast_succ] at e
    have hq : (((k+1:ℕ):ℚ)) • p.coeff (k+1) = 0 := by
      rw [Nat.cast_smul_eq_nsmul,nsmul_eq_mul,(Nat.cast_commute _ _).eq]
      exact e
    exact (smul_eq_zero.mp hq).resolve_left (by positivity)

def taggedEuler (h : ∀ l : List Bool, n ≤ l.length → word x y l = 0) :
    Euler (tagged x) (tagged y) n where
  D := eulerD A
  deriv := eulerD_deriv
  first := eulerD_tagged x
  second := eulerD_tagged y
  vanishes := by
    intro l hl
    rw [word_tagged,h _ hl,map_zero,zero_mul]
  injective _ hp := eulerD_injective (no_constant hp)

def atOne (A : Type) [Ring A] : A[X] →+* A :=
  eval₂RingHom' (RingHom.id A) 1 (fun _ => Commute.one_right _)

omit [Algebra ℚ A] in
lemma atOne_tagged (x : A) : atOne A (tagged x) = x := by
  rw [tagged,map_mul]
  change eval₂ (RingHom.id A) 1 (C x) * eval₂ (RingHom.id A) 1 X = x
  rw [eval₂_C,eval₂_X,mul_one]
  rfl

end HaefligerThurston.Hopf.Dynkin
