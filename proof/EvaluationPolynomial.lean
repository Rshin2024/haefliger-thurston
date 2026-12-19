import EvaluationFace
import Mathlib.RingTheory.Polynomial.Basic
/-!
# Differential chart in the independent formal variable T

The variable is spatially constant. Evaluation at any flat element gives
a differential map. At the intermediate substitution stage the target is
itself a polynomial chart, so all terms have nonnegative T degree.
-/
noncomputable section
namespace HaefligerThurston.Evaluation.Poly
open Polynomial
variable {ι A B : Type} [DecidableEq ι] [CommRing A] [CommRing B]
  [Algebra ℚ A] [Algebra ℚ B]

def lift (d : Derivation ℚ A A) : A →+* TrivSqZeroExt A[X] A[X] where
  toFun a := TrivSqZeroExt.inl (C a) + TrivSqZeroExt.inr (C (d a))
  map_zero' := by apply TrivSqZeroExt.ext <;> simp
  map_one' := by apply TrivSqZeroExt.ext <;> simp
  map_add' a b := by apply TrivSqZeroExt.ext <;> simp
  map_mul' a b := by
    apply TrivSqZeroExt.ext <;> simp [Derivation.leibniz]
    exact mul_comm _ _

def both (d : Derivation ℚ A A) : A[X] →+* TrivSqZeroExt A[X] A[X] :=
  eval₂RingHom (lift d) (TrivSqZeroExt.inl X)

lemma both_C (d : Derivation ℚ A A) (a : A) : both d (C a) = lift d a := by
  simp [both]
lemma both_X (d : Derivation ℚ A A) : both d X = TrivSqZeroExt.inl X := by
  simp [both]

lemma first (d : Derivation ℚ A A) (p : A[X]) : (both d p).fst = p := by
  induction p using Polynomial.induction_on with
  | C a => rw [both_C];simp [lift]
  | add p q hp hq => rw [map_add, TrivSqZeroExt.fst_add,hp,hq]
  | monomial n a ih => rw [pow_succ,←mul_assoc,map_mul,TrivSqZeroExt.fst_mul,ih,both_X];simp

def derive (d : Derivation ℚ A A) : Derivation ℚ A[X] A[X] :=
  let s := (TrivSqZeroExt.sndHom A[X] A[X]).toAddMonoidHom
  Derivation.mk' (s.comp (both d).toAddMonoidHom).toRatLinearMap (by
    intro p q
    change (both d (p*q)).snd = p • (both d q).snd + q • (both d p).snd
    rw [map_mul,TrivSqZeroExt.snd_mul, first, first, IsCentralScalar.op_smul_eq_smul])

@[simp] lemma derive_C (d : Derivation ℚ A A) (a : A) : derive d (C a) = C (d a) := by
  change (both d (C a)).snd = _
  rw [both_C];simp [lift]

@[simp] lemma derive_X (d : Derivation ℚ A A) : derive d X = 0 := by
  change (both d X).snd = _
  rw [both_X]; rfl

@[simp] lemma derive_X_pow (d : Derivation ℚ A A) (n : ℕ) : derive d (X^n) = 0 := by
  rw [Derivation.leibniz_pow];simp

lemma derive_term (d : Derivation ℚ A A) (a : A) (n : ℕ) :
    derive d (C a * X^n) = C (d a) * X^n := by
  rw [Derivation.leibniz,derive_C,derive_X_pow, smul_zero, zero_add, smul_eq_mul, mul_comm]

def poly (B : Chart ι A) : Chart ι A[X] where
  d i := derive (B.d i)
  coord i := C (B.coord i)
  commute i j p := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add,hp,hq]
    | monomial n a =>
      rw [←C_mul_X_pow_eq_monomial,derive_term,derive_term,derive_term,derive_term,B.commute]
  onCoord i j := by rw [derive_C,B.onCoord]; split <;> simp

lemma flat (B : Chart ι A) : Flat (poly B) X := fun _ => derive_X _

def embed (B : Chart ι A) : DiffMap B (poly B) where
  hom := C
  d i a := (derive_C (B.d i) a).symm
  coord _ := rfl

variable {S : Chart ι A} {T : Chart ι B} {z : B}

def extend (φ : DiffMap S T) (hz : Flat T z) : DiffMap (poly S) T where
  hom := eval₂RingHom φ.hom z
  d i p := by
    change eval₂RingHom _ _ (derive (S.d i) p) = _
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add,map_add,hp,hq,map_add,map_add]
    | monomial n a =>
      rw [←C_mul_X_pow_eq_monomial, derive_term, map_mul, map_pow, map_mul, map_pow]
      simp [Derivation.leibniz, (hz.pow n) i, φ.d, mul_comm]
  coord i := by change eval₂RingHom _ _ (C _) = _;simp [φ.coord]

@[simp] lemma extend_C (φ : DiffMap S T) (hz : Flat T z) (a : A) :
    (extend φ hz).hom (C a) = φ.hom a := by simp [extend]
@[simp] lemma extend_X (φ : DiffMap S T) (hz : Flat T z) :
    (extend φ hz).hom X = z := by simp [extend]

lemma supp (φ : DiffMap S T) (hz : Flat T z) {I : Ideal A} {K : Ideal B}
    (h : ∀ a ∈ I, φ.hom a ∈ K) {f : A[X]} (hf : f ∈ Ideal.map C I) :
    (extend φ hz).hom f ∈ K := by
  induction hf using Submodule.span_induction with
  | mem _ e =>
    obtain ⟨a,ha,rfl⟩ := e
    rw [extend_C];exact h a ha
  | zero => rw [map_zero];exact K.zero_mem
  | add _ _ _ _ hp hq => rw [map_add];exact K.add_mem hp hq
  | smul a p _ hp => rw [smul_eq_mul,map_mul]; exact K.mul_mem_left _ hp

end HaefligerThurston.Evaluation.Poly
