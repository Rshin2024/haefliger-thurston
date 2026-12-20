import HigherRealUniversal

/-!
# Evaluating derivative-before-coordinate symbols in a Weyl module

The coefficient evaluation and the commuting derivative evaluation
need not commute with each other. On a single monomial, apply the
coefficient first and then the derivative power.
-/

noncomputable section
namespace HaefligerThurston.Pinned.Ordered
open Module MvPolynomial

variable {B I Y : Type} [CommRing B] [Algebra ℚ B] [AddCommGroup Y] [Module ℚ Y]

structure Cell (B I Y : Type) [CommRing B] [Algebra ℚ B]
    [AddCommGroup Y] [Module ℚ Y] where
  coeff : B →ₐ[ℚ] End ℚ Y
  D : I → End ℚ Y
  comm : ∀ i j, Commute (D i) (D j)

variable (E : Cell B I Y)

def powers : MvPolynomial I ℚ →ₐ[ℚ] End ℚ Y := evaluate E.D E.comm

def applyTerm (a : I →₀ ℕ) : B →ₗ[ℚ] End ℚ Y :=
  (LinearMap.mulLeft ℚ (powers E (monomial a 1))).comp E.coeff.toLinearMap

def act : MvPolynomial I B →ₗ[ℚ] End ℚ Y :=
  (Finsupp.lsum ℚ (applyTerm E)).comp (AddMonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap

lemma act_monomial (a : I →₀ ℕ) (b : B) :
    act E (monomial a b) = powers E (monomial a 1) * E.coeff b := by
  change Finsupp.lsum ℚ (applyTerm E) (Finsupp.single a b) = _
  rw [Finsupp.lsum_single]
  rfl

lemma act_C (b : B) : act E (C b) = E.coeff b := by
  change act E (monomial 0 b) = _
  rw [act_monomial,show (monomial 0 1 : MvPolynomial I ℚ) = 1 from rfl,map_one,one_mul]

lemma act_one : act E 1 = 1 := by simpa using act_C E 1

lemma act_X (i : I) (p : MvPolynomial I B) :
    act E (X i * p) = E.D i * act E p := by
  rw [p.as_sum,Finset.mul_sum,map_sum,map_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h (s : B) : X i * monomial a s = monomial (Finsupp.single i 1 + a) s := by
    rw [X,monomial_mul_monomial,one_mul]
  have eq : monomial (Finsupp.single i 1 + a) (1:ℚ) = X i * monomial a 1 := by
    rw [X,monomial_mul_monomial,one_mul]
  have he : powers E (X i) = E.D i := evaluate_X _ _ _
  rw [h,act_monomial,act_monomial,eq,map_mul,he,mul_assoc]

lemma act_right (c : B) (p : MvPolynomial I B) :
    act E (C c * p) = act E p * E.coeff c := by
  rw [p.as_sum,Finset.mul_sum,map_sum,map_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [C_mul_monomial,act_monomial,act_monomial,mul_comm c,map_mul,mul_assoc]

lemma act_constant (c : B) (h : ∀ i, Commute (E.D i) (E.coeff c)) (p : MvPolynomial I B) :
    act E (C c * p) = E.coeff c * act E p := by
  induction p using MvPolynomial.induction_on with
  | C b => rw [←map_mul,act_C,act_C,map_mul]
  | add p q hp hq => rw [mul_add,map_add,hp,hq,map_add,mul_add]
  | mul_X p i hp =>
    rw [mul_comm p,mul_left_comm,act_X,hp,act_X,←mul_assoc,(h i).eq,mul_assoc]

def mulX (x : B) (i : I) : End ℚ (MvPolynomial I B) :=
  LinearMap.mulLeft ℚ (C x) - (pderiv i).toLinearMap.restrictScalars ℚ

lemma mulX_apply (x : B) (i : I) (p : MvPolynomial I B) :
    mulX x i p = C x * p - pderiv i p := rfl

lemma act_coordinate [DecidableEq I] (x : B) (i : I)
    (h : ∀ j, E.D j * E.coeff x - E.coeff x * E.D j = if j=i then 1 else 0)
    (p : MvPolynomial I B) : act E (mulX x i p) = E.coeff x * act E p := by
  induction p using MvPolynomial.induction_on with
  | C b => rw [mulX_apply,pderiv_C,sub_zero,←map_mul,act_C,act_C,map_mul]
  | add p q hp hq => rw [map_add,map_add,hp,hq,map_add,mul_add]
  | mul_X p j hp =>
    have h1 : mulX x i (p * X j) =
        X j * mulX x i p - (if j=i then p else 0) := by
      rw [mulX_apply,mulX_apply,pderiv_mul]
      by_cases e : j=i
      · subst j;rw [pderiv_X_self,ite_eq_left rfl];ring
      · rw [pderiv_X_of_ne e,ite_eq_right e];ring
    have h2 : act E (if j=i then p else 0) = (if j=i then 1 else 0) * act E p := by
      split <;> simp
    rw [h1,map_sub,act_X,hp,h2,←h j,mul_comm p,act_X,←mul_assoc,sub_mul,sub_sub_cancel,
      mul_assoc]

def evaluateAt : Y →ₗ[ℚ] MvPolynomial I B →ₗ[ℚ] Y := (act E).flip

lemma evaluateAt_apply (y : Y) (p : MvPolynomial I B) : evaluateAt E y p = act E p y := rfl

lemma natural {Z : Type} [AddCommGroup Z] [Module ℚ Z] (F : Cell B I Z)
    (l : Y →ₗ[ℚ] Z)
    (hc : ∀ b y, l (E.coeff b y) = F.coeff b (l y))
    (hd : ∀ i y, l (E.D i y) = F.D i (l y)) (y : Y) (p : MvPolynomial I B) :
    l (act E p y) = act F p (l y) := by
  induction p using MvPolynomial.induction_on with
  | C b => rw [act_C,act_C,hc]
  | add p q hp hq => simp only [map_add,LinearMap.add_apply,hp,hq]
  | mul_X p i => rename_i ih;rw [mul_comm p,act_X,act_X,End.mul_apply,End.mul_apply,hd,ih]

end HaefligerThurston.Pinned.Ordered
