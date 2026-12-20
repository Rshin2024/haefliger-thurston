import HigherRealLaurent
import HigherRealCEFormula

/-!
# The unpinned positive currents and their translation complement

Pinning at t=0 imposes no further restriction on a positive current.
Evaluation at the anchor is split by (t/τ)∂_j.
-/

noncomputable section
namespace HaefligerThurston.Pinned
open Module MvPolynomial

variable {A R : Type} [CommRing A]

lemma origin_time (t : A) (p : Scalar R A) :
    constantCoeff (atTime t p) = atOrigin t p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [atTime,atOrigin]
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p x hp =>
    rw [map_mul,map_mul,hp,map_mul]
    cases x <;> simp [atTime,atOrigin]

abbrev Positive (R A : Type) [CommRing A] := K R (0:A)

lemma positive_iff (f : Vec R A) :
    f ∈ pinned R 0 ↔ ∀ j, atTime (0:A) (f j) = 0 := by
  refine ⟨fun h j => (h j).1,fun h j => ⟨h j,?_⟩⟩
  rw [←origin_time,h,map_zero]

namespace Positive
variable (t : Aˣ)

def ofPinned : K R (t:A) →ₗ[A] Positive R A :=
  (pinned R (t:A)).subtype.codRestrict (pinned R (0:A)) fun f =>
    (positive_iff f.val).mpr (K.time f)

def retract : Positive R A →ₗ[A] K R (t:A) := (pin t).comp (pinned R (0:A)).subtype

lemma retract_pinned (f : K R (t:A)) : retract t (ofPinned t f) = f := pin_fixed _ _

lemma bracket [Fintype R] (f g : K R (t:A)) :
    ofPinned t ⁅f,g⁆ = ⁅ofPinned t f,ofPinned t g⁆ := rfl

def evalAt (f : Positive R A) (a : R) := atTime (t:A) (f.val a)

def value (j : R) : Dual A (Positive R A) :=
  (atOrigin (t:A)).toLinearMap.comp
    ((LinearMap.proj j).comp (pinned R (0:A)).subtype)

variable [DecidableEq R]

def translation (a : R) : Positive R A :=
  ⟨fun j => if j=a then C (↑t⁻¹ : A) * X none else 0, by
    apply (positive_iff _).mpr
    intro j
    by_cases h : j=a <;> simp [h,atTime]⟩

def coordinates (R : Type) [DecidableEq R] (t : Aˣ) :
    Koszul.Coordinates A (Positive R A) R where
  e := translation t
  u := value t
  dual j a := by
    change atOrigin (t:A) (if j=a then C (↑t⁻¹ : A) * X none else 0 : Scalar R A) = _
    by_cases h : j=a <;> simp [h,atOrigin]

lemma value_eval (f : Positive R A) (a : R) :
    constantCoeff (evalAt t f a) = (coordinates R t).u a f :=
  origin_time _ _

lemma image (f : Positive R A) (h : ∀ j, (coordinates R t).u j f = 0) :
    ∃ g, ofPinned t g = f :=
  ⟨⟨f.val,fun j => ⟨f.time j,h j⟩⟩,Subtype.ext rfl⟩

end Positive
end HaefligerThurston.Pinned
