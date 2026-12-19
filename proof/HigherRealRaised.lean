import HigherRealOther
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# The translated unpinned coefficient representation

The extra polynomial variables η are the derivative symbols at the
first copy. Its left translated coordinates act by −∂/∂η, and its
left derivatives by multiplication by η. The other cells continue
to act on the marked coefficient factor.
-/

noncomputable section
namespace HaefligerThurston.Pinned
open Module MvPolynomial
open scoped TensorProduct

abbrev Raised (R : Type) [Fintype R] {J A : Type} [CommRing A] (τ : Option J → Aˣ) :=
  CE.Big A R (Marked R τ)

namespace Raised
variable {R J A : Type} [CommRing A] [Fintype R] [DecidableEq R] (τ : Option J → Aˣ)

omit [Fintype R] in
lemma op_single (a : R) : Koszul.op (X a : MvPolynomial R A) = -Op.D a :=
  LinearMap.ext fun p => Koszul.op_X a p

omit [Fintype R] in
lemma ML (p : MvPolynomial R A) (a : R) :
    Op.M a * Koszul.op p = Koszul.op (pderiv a p) + Koszul.op p * Op.M a := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    have e : Koszul.op (C r : MvPolynomial R A) = algebraMap A (Op.Operators A R) r :=
      AlgHom.commutes _ _
    rw [pderiv_C,map_zero,zero_add,e,Algebra.commutes]
  | add p q hp hq => simp only [map_add,mul_add,add_mul,hp,hq];abel
  | mul_X p x hp =>
    have hx : (Op.M a : Op.Operators A R) * Koszul.op (X x) =
        Koszul.op (pderiv a (X x)) + Koszul.op (X x) * Op.M a := by
      apply LinearMap.ext
      intro v
      simp only [End.mul_apply,Op.M_apply,Koszul.op_X,LinearMap.add_apply,pderiv_mul]
      by_cases h : x=a
      · subst x
        rw [pderiv_X_self,map_one,End.one_apply]
        ring
      · rw [pderiv_X_of_ne h,pderiv_X_of_ne (Ne.symm h),map_zero,LinearMap.zero_apply]
        ring
    rw [map_mul,←mul_assoc,hp,add_mul,mul_assoc (Koszul.op p),hx,pderiv_mul,
      map_add,map_mul,map_mul,mul_add,add_assoc,←mul_assoc]

lemma first_TL (t : A) (f : Vec R A) (p : Scalar R A) :
    (∑ a, Koszul.op (atTime t (f a)) * Op.M a) * Koszul.op (atTime t p) -
      Koszul.op (atTime t p) * (∑ a, Koszul.op (atTime t (f a)) * Op.M a) =
    Koszul.op (atTime t (transport f p)) := by
  simp only [Finset.sum_mul,Finset.mul_sum,←Finset.sum_sub_distrib,
    transport,map_sum,map_mul,time_partial]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_assoc,ML,mul_add,←mul_assoc,←mul_assoc,←map_mul Koszul.op (atTime t p),
    mul_comm (atTime t p),map_mul,add_sub_cancel_right]

abbrev first (R : Type) [Fintype R] (τ : Option J → Aˣ) :
    End A (MvPolynomial R A) →ₐ[A] End A (Raised R τ) :=
  End.rTensorAlgHom A _ _

abbrev second (R : Type) [Fintype R] (τ : Option J → Aˣ) :
    End A (Marked R τ) →ₐ[A] End A (Raised R τ) :=
  End.lTensorAlgHom A _ _

omit [DecidableEq R] in
lemma first_apply (F : End A (MvPolynomial R A)) (p : MvPolynomial R A) (v : Marked R τ) :
    first R τ F (p ⊗ₜ[A] v) = (F p) ⊗ₜ[A] v := LinearMap.rTensor_tmul _ _ _ _

omit [DecidableEq R] in
lemma second_apply (F : End A (Marked R τ)) (p : MvPolynomial R A) (v : Marked R τ) :
    second R τ F (p ⊗ₜ[A] v) = p ⊗ₜ[A] F v := LinearMap.lTensor_tmul _ _ _ _

omit [DecidableEq R] in
lemma commute (F : End A (MvPolynomial R A)) (G : End A (Marked R τ)) :
    Commute (second R τ G) (first R τ F) := by
  apply TensorProduct.ext'
  intro p v
  rw [End.mul_apply,End.mul_apply,first_apply,second_apply,second_apply,first_apply]

def cell : Cell R (0:A) (Raised R τ) where
  L := (first R τ).comp (Koszul.op.comp (atTime (τ none : A)))
  U a := first R τ (Op.M a)
  B a b := second R τ (Marked.E τ a b)
  UU a b := (Op.MM a b).map _
  BU i j a := commute τ _ _
  BL i j p := commute τ _ _
  BB i j a b := by
    erw [←map_mul,←map_mul,←map_sub (second R τ),Marked.E_bracket,map_sub (second R τ)]
    split_ifs <;> simp only [map_zero]
  TL f p := by
    simp only [AlgHom.comp_apply,←map_mul (first R τ),←map_sum (first R τ),
      ←map_sub (first R τ),first_TL]

variable [Fintype J]

def rem : Positive R A →ₗ[A] End A (Raised R τ) :=
  (second R τ).toLinearMap.comp (Marked.other τ)

lemma rem_lie (f g : Positive R A) :
    rem τ ⁅f,g⁆ = rem τ f * rem τ g - rem τ g * rem τ f := by
  simp only [rem,LinearMap.comp_apply,AlgHom.toLinearMap_apply,Marked.other_lie]
  erw [map_sub (second R τ),map_mul,map_mul]

lemma rem_cell (f g : Positive R A) : Commute (rem τ f) ((cell τ).rho g) := by
  rw [Cell.rho_apply]
  refine Commute.sub_right (R:=End A (Raised R τ)) ?_ ?_
  · apply Commute.sum_right
    exact fun _ _ => (commute τ _ _).mul_right (commute τ _ _)
  · apply Commute.sum_right
    intro a _
    apply Commute.sum_right
    exact fun b _ => (commute τ _ _).mul_right ((Marked.E_other τ a b f).symm.map (second R τ))

def rho : Positive R A →ₗ[A] End A (Raised R τ) := (cell τ).rho + rem τ

lemma rho_lie (f g : Positive R A) :
    rho τ ⁅f,g⁆ = rho τ f * rho τ g - rho τ g * rho τ f := by
  simp only [rho,LinearMap.add_apply,Cell.rho_lie,rem_lie,add_mul,mul_add,
    (rem_cell τ f g).eq,(rem_cell τ g f).eq]
  abel

instance : LieRingModule (Positive R A) (Raised R τ) where
  bracket f v := rho τ f v
  add_lie f g v := LinearMap.congr_fun (map_add (rho τ) f g) v
  lie_add f v w := map_add (rho τ f) v w
  leibniz_lie f g v := by
    change rho τ f (rho τ g v) = rho τ ⁅f,g⁆ v + rho τ g (rho τ f v)
    rw [rho_lie,LinearMap.sub_apply,End.mul_apply,End.mul_apply,sub_add_cancel]

instance : LieModule A (Positive R A) (Raised R τ) where
  smul_lie a f v := LinearMap.congr_fun (map_smul (rho τ) a f) v
  lie_smul a f v := map_smul (rho τ f) a v

end Raised
end HaefligerThurston.Pinned
