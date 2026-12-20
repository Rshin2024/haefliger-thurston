import SmoothHomology
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.RingTheory.Derivation.Basic

/-! Adjoining arbitrarily many formal jet variables. The total
derivatives act on the coefficients and shift the jet indices. -/
noncomputable section
namespace HaefligerThurston.Jets
open MvPolynomial
variable {A σ ι : Type} [CommRing A] [Algebra ℚ A]

def coeffLift (σ : Type) (d : Derivation ℚ A A) :
    A →+* TrivSqZeroExt (MvPolynomial σ A) (MvPolynomial σ A) where
  toFun x := TrivSqZeroExt.inl (C x) + TrivSqZeroExt.inr (C (d x))
  map_zero' := by apply TrivSqZeroExt.ext <;> simp
  map_one' := by apply TrivSqZeroExt.ext <;> simp
  map_add' x y := by apply TrivSqZeroExt.ext <;> simp
  map_mul' x y := by
    apply TrivSqZeroExt.ext <;> simp [Derivation.leibniz]
    exact mul_comm _ _

def first (d : Derivation ℚ A A) (inc : σ → σ) :
    MvPolynomial σ A →+* TrivSqZeroExt (MvPolynomial σ A) (MvPolynomial σ A) :=
  eval₂Hom (coeffLift σ d) (fun i => TrivSqZeroExt.inl (X i) + TrivSqZeroExt.inr (X (inc i)))

lemma first_fst (d : Derivation ℚ A A) (inc : σ → σ) (p : MvPolynomial σ A) :
    (first d inc p).fst = p := by
  induction p using MvPolynomial.induction_on with
  | C x => rw [first,eval₂Hom_C];simp [coeffLift]
  | add p q h k => rw [map_add,TrivSqZeroExt.fst_add,h,k]
  | mul_X p i h =>
    rw [map_mul, TrivSqZeroExt.fst_mul,h,first,eval₂Hom_X'];simp

def extend (d : Derivation ℚ A A) (inc : σ → σ) :
    Derivation ℚ (MvPolynomial σ A) (MvPolynomial σ A) :=
  let B := MvPolynomial σ A
  let snd := (TrivSqZeroExt.sndHom B B).toAddMonoidHom
  Derivation.mk' (snd.comp (first d inc).toAddMonoidHom).toRatLinearMap (by
    intro p q
    change (first d inc (p*q)).snd = p • (first d inc q).snd + q • (first d inc p).snd
    rw [map_mul,TrivSqZeroExt.snd_mul,first_fst,first_fst,IsCentralScalar.op_smul_eq_smul])

@[simp] theorem extend_C (d : Derivation ℚ A A) (inc : σ → σ) (x : A) :
    extend d inc (C x) = C (d x) := by
  change (first d inc (C x)).snd = _
  rw [first,eval₂Hom_C];simp [coeffLift]

@[simp] theorem extend_X (d : Derivation ℚ A A) (inc : σ → σ) (x : σ) :
    extend d inc (X x) = X (inc x) := by
  change (first d inc (X x)).snd = _
  rw [first,eval₂Hom_X'];simp

theorem extend_commute (d e : Derivation ℚ A A) (inc next : σ → σ)
    (h : ∀ a, d (e a) = e (d a)) (k : ∀ i, inc (next i) = next (inc i))
    (p : MvPolynomial σ A) :
    extend d inc (extend e next p) = extend e next (extend d inc p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [extend_C,h]
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p i hp =>
    simp only [Derivation.leibniz,smul_eq_mul,extend_X,map_add,hp,k]
    ring

variable [DecidableEq ι]

abbrev Variables (ι J : Type) := J × (ι → ℕ)

def shift {J : Type} (i : ι) : Variables ι J → Variables ι J :=
  fun p => (p.1, p.2 + Pi.single i 1)

def chart (B : Chart ι A) (J : Type) : Chart ι (MvPolynomial (Variables ι J) A) where
  d i := extend (B.d i) (shift i)
  coord i := C (B.coord i)
  commute i j := extend_commute _ _ _ _ (B.commute i j)
    (by intro p; simp [shift,add_right_comm])
  onCoord i j := by
    rw [extend_C,B.onCoord];split <;> simp

end HaefligerThurston.Jets
