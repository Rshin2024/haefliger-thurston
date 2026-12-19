import Mathlib.Algebra.Lie.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Polynomial currents and the pinned Lie algebra

The variable none is the current parameter t. Spatial derivation never
differentiates t. The pinned fields are those zero at t=0 and with zero
value at the spatial origin at the anchor parameter.
-/

noncomputable section
namespace HaefligerThurston.Pinned
open MvPolynomial

variable {A R I : Type} [CommRing A]

lemma partial_comm (a b : I) (p : MvPolynomial I A) :
    pderiv a (pderiv b p) = pderiv b (pderiv a p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C x => simp
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p i hp =>
    have h (u v : I) : pderiv u (pderiv v (X i : MvPolynomial I A)) = 0 := by
      by_cases e : i = v
      · subst i;simp
      · rw [pderiv_X_of_ne e,map_zero]
    simp only [pderiv_mul,map_add,h,hp]
    ring

abbrev Scalar (R A : Type) [CommRing A] := MvPolynomial (Option R) A
abbrev Vec (R A : Type) [CommRing A] := R → Scalar R A

def atTime (t : A) : Scalar R A →ₐ[A] MvPolynomial R A :=
  aeval fun j => match j with
  | none => C t
  | some a => X a

def atOrigin (t : A) : Scalar R A →ₐ[A] A :=
  aeval fun j => match j with
  | none => t
  | some _ => 0

lemma time_partial (t : A) (a : R) (p : Scalar R A) :
    atTime t (pderiv (some a) p) = pderiv a (atTime t p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C x => simp [atTime]
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p x hp =>
    have h : atTime t (pderiv (some a) (X x : Scalar R A)) =
        pderiv a (atTime t (X x)) := by
      cases x with
      | none => simp [atTime]
      | some b =>
        by_cases e : b=a
        · subst b;simp [atTime]
        · simp [atTime,e]
    simp only [pderiv_mul,map_add,map_mul,hp,h]

variable [Fintype R]

def transport (f : Vec R A) (p : Scalar R A) : Scalar R A :=
  ∑ a, f a * pderiv (some a) p

lemma transport_add (f : Vec R A) (p q : Scalar R A) :
    transport f (p+q) = transport f p + transport f q := by
  simp [transport,mul_add,Finset.sum_add_distrib]

lemma transport_sub (f : Vec R A) (p q : Scalar R A) :
    transport f (p-q) = transport f p - transport f q := by
  simp [transport,mul_sub,Finset.sum_sub_distrib]

lemma transport_mul (f : Vec R A) (p q : Scalar R A) :
    transport f (p*q) = transport f p * q + p * transport f q := by
  simp only [transport,pderiv_mul,Finset.sum_mul,Finset.mul_sum,←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

def br (f g : Vec R A) : Vec R A := fun i =>
  transport f (g i) - transport g (f i)

lemma transport_comm (f g : Vec R A) (p : Scalar R A) :
    transport f (transport g p) - transport g (transport f p) = transport (br f g) p := by
  have h (u v : Vec R A) :
      transport u (transport v p) =
        (∑ j, transport u (v j) * pderiv (some j) p) +
        ∑ j, ∑ a, v j * u a * pderiv (some a) (pderiv (some j) p) := by
    unfold transport
    simp only [map_sum,pderiv_mul,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [h,h]
  have swap : (∑ j, ∑ a, g j * f a * pderiv (some a) (pderiv (some j) p)) =
      ∑ j, ∑ a, f j * g a * pderiv (some a) (pderiv (some j) p) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => by
      rw [partial_comm,mul_comm (g a)]
  rw [swap,add_sub_add_right_eq_sub]
  simp only [transport,br,sub_mul,Finset.sum_sub_distrib]

lemma br_add (f g h : Vec R A) : br f (g+h) = br f g + br f h := by
  funext a
  simp only [br,Pi.add_apply,transport,map_add,add_mul,mul_add,Finset.sum_add_distrib]
  abel

lemma add_br (f g h : Vec R A) : br (f+g) h = br f h + br g h := by
  funext a
  simp only [br,Pi.add_apply,transport,map_add,add_mul,mul_add,Finset.sum_add_distrib]
  abel

lemma br_smul (f g : Vec R A) (r : A) : br f (r • g) = r • br f g := by
  funext a
  simp only [br,Pi.smul_apply,transport,Derivation.map_smul,smul_mul_assoc,mul_smul_comm,
    Finset.smul_sum,smul_sub]

lemma br_jacobi (f g h : Vec R A) :
    br f (br g h) = br (br f g) h + br g (br f h) := by
  funext a
  simp only [Pi.add_apply,br,transport_sub]
  rw [←transport_comm,←transport_comm,←transport_comm]
  abel

end HaefligerThurston.Pinned
