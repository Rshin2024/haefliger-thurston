import HigherRealChart
import JetIdeal
import Mathlib.Algebra.Polynomial.Laurent

/-!
# Laurent extension of the differential coefficient algebra

The exponent belongs to the coefficient algebra only. Wedges and
tensor products of fields are over the rationals.
-/

noncomputable section
namespace HaefligerThurston.WeightedJets
open Module LaurentPolynomial

variable {A R : Type} [CommRing A] [Algebra ℚ A]
abbrev Series (A : Type) [CommRing A] := LaurentPolynomial A

def term (n : ℤ) : A →ₗ[ℚ] Series A := AddMonoidAlgebra.lsingle n

lemma term_eq (n : ℤ) (a : A) : term n a = C a * T n := single_eq_C_mul_T _ _

lemma term_zero (a : A) : term 0 a = C a := rfl

lemma term_mul (n m : ℤ) (a b : A) : term n a * term m b = term (n+m) (a*b) :=
  AddMonoidAlgebra.single_mul_single n m a b

lemma const_term (n : ℤ) (a b : A) : C a * term n b = term n (a*b) := by
  rw [←term_zero,term_mul,zero_add]

lemma term_shift (n m : ℤ) (a : A) : T n * term m a = term (n+m) a := by
  rw [show T n = term n (1:A) from rfl,term_mul,one_mul]

@[elab_as_elim] lemma induction {P : Series A → Prop} (f : Series A)
    (add : ∀ x y, P x → P y → P (x+y)) (one : ∀ n a, P (term n a)) : P f :=
  LaurentPolynomial.induction_on' f add (fun n a => term_eq n a ▸ one n a)

def onCoeff (g : End ℚ A) : End ℚ (Series A) :=
  (AddMonoidAlgebra.coeffLinearEquiv ℚ).symm.toLinearMap.comp
    ((Finsupp.mapRange.linearMap g).comp (AddMonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap)

lemma onCoeff_term (g : End ℚ A) (n : ℤ) (a : A) :
    onCoeff g (term n a) = term n (g a) := by
  apply (AddMonoidAlgebra.coeffLinearEquiv ℚ).injective
  rw [onCoeff,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply,
    LinearMap.comp_apply,LinearEquiv.coe_coe,Finsupp.mapRange.linearMap_apply]
  change Finsupp.mapRange _ _ (Finsupp.single n a) = _
  rw [Finsupp.mapRange_single]
  rfl

def extend (d : Derivation ℚ A A) : Derivation ℚ (Series A) (Series A) :=
  Derivation.mk' (onCoeff d.toLinearMap) (by
    intro x y
    induction x using induction with
    | add x y hx hy =>
      simp only [add_mul,map_add,hx,hy,add_smul,smul_add];abel
    | one i a =>
      induction y using induction with
      | add x y hx hy => simp only [mul_add,map_add,hx,hy,add_smul,smul_add];abel
      | one j b =>
        simp only [term_mul,onCoeff_term,smul_eq_mul,add_comm j i,←map_add]
        exact congrArg (term (i+j)) (d.leibniz _ _))

lemma extend_term (d : Derivation ℚ A A) (n : ℤ) (a : A) :
    extend d (term n a) = term n (d a) := onCoeff_term d.toLinearMap _ _

lemma extend_C (d : Derivation ℚ A A) (a : A) : extend d (C a) = C (d a) := extend_term d 0 a

lemma extend_T (d : Derivation ℚ A A) (n : ℤ) : extend d (T n) = 0 := by
  rw [show T n = term n (1:A) from rfl,extend_term,Derivation.map_one_eq_zero,map_zero]

variable [DecidableEq R] (B : Chart R A)

def chart : Chart R (Series A) where
  d i := extend (B.d i)
  coord i := C (B.coord i)
  commute i j f := by
    induction f using induction with
    | add _ _ h k => simp only [map_add,h,k]
    | one n a => rw [extend_term,extend_term,extend_term,extend_term,B.commute]
  onCoord i j := by rw [extend_C,B.onCoord];split <;> simp

def lower (A : Type) [CommRing A] [Algebra ℚ A] (r : ℤ) : Submodule ℚ (Series A) :=
  Submodule.span ℚ {x | ∃ n : ℤ, r ≤ n ∧ ∃ a : A, term n a = x}

variable {r t : ℤ} {x y : Series A}

lemma term_lower {n : ℤ} (h : r ≤ n) (a : A) : term n a ∈ lower A r :=
  Submodule.subset_span ⟨n,h,a,rfl⟩

lemma lower_mono (h : r ≤ t) : lower A t ≤ lower A r := by
  refine Submodule.span_mono ?_
  rintro _ ⟨n,hn,a,rfl⟩
  exact ⟨n,h.trans hn,a,rfl⟩

lemma lower_mul (hx : x ∈ lower A r) (hy : y ∈ lower A t) :
    x*y ∈ lower A (r+t) := by
  induction hx using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨n,hn,a,rfl⟩ := h
    induction hy using Submodule.span_induction with
    | mem _ h => obtain ⟨m,hm,b,rfl⟩ := h;rw [term_mul];exact term_lower (by omega) _
    | zero => rw [mul_zero];exact Submodule.zero_mem _
    | add _ _ _ _ h k => rw [mul_add];exact Submodule.add_mem _ h k
    | smul c _ _ h => rw [mul_smul_comm];exact Submodule.smul_mem _ _ h
  | zero => rw [zero_mul];exact Submodule.zero_mem _
  | add _ _ _ _ h k => rw [add_mul];exact Submodule.add_mem _ h k
  | smul c _ _ h => rw [smul_mul_assoc];exact Submodule.smul_mem _ _ h

lemma lower_C (a : A) : C a ∈ lower A 0 := term_lower le_rfl a
lemma lower_T (n : ℤ) : T n ∈ lower A n := term_lower le_rfl (1:A)

lemma lower_const (a : A) (hx : x ∈ lower A r) : C a * x ∈ lower A r := by
  simpa only [zero_add] using lower_mul (lower_C a) hx

lemma lower_map (g : End ℚ A) (hx : x ∈ lower A r) : onCoeff g x ∈ lower A r := by
  induction hx using Submodule.span_induction with
  | mem _ h => obtain ⟨n,hn,a,rfl⟩ := h;rw [onCoeff_term];exact term_lower hn _
  | zero => rw [map_zero];exact Submodule.zero_mem _
  | add _ _ _ _ h k => rw [map_add];exact Submodule.add_mem _ h k
  | smul _ _ _ h => rw [map_smul];exact Submodule.smul_mem _ _ h

end HaefligerThurston.WeightedJets
