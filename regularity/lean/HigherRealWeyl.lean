import HigherRealCell
import HigherRealSymbols

/-! The polynomial Weyl operations in derivative-before-coordinate order. -/

noncomputable section
namespace HaefligerThurston.Pinned
open Module MvPolynomial

variable {A R J I : Type} [CommRing A]

namespace Op
abbrev Operators (A I : Type) [CommRing A] := End A (MvPolynomial I A)

def M (x : I) : Operators A I := LinearMap.mulLeft A (X x)
def D (x : I) : Operators A I := (pderiv x).toLinearMap

lemma M_apply (x : I) (f : MvPolynomial I A) : M x f = X x * f := rfl
lemma D_apply (x : I) (f : MvPolynomial I A) : D x f = pderiv x f := rfl

lemma MM (x y : I) : Commute (M x : Operators A I) (M y) :=
  LinearMap.ext fun f => mul_left_comm (X x) (X y) f

lemma DD (x y : I) : Commute (D x : Operators A I) (D y) :=
  LinearMap.ext fun f => partial_comm _ _ f

lemma DM_same (x : I) : (D x : Operators A I) * M x = M x * D x + 1 := by
  apply LinearMap.ext
  intro f
  simp only [End.mul_apply,D_apply,M_apply,pderiv_mul,pderiv_X_self,LinearMap.add_apply,
    End.one_apply]
  ring

lemma DM {x y : I} (h : x ≠ y) : Commute (D x : Operators A I) (M y) := by
  apply LinearMap.ext
  intro f
  simp only [End.mul_apply,D_apply,M_apply,pderiv_mul,pderiv_X_of_ne h.symm]
  ring

lemma DM_all [DecidableEq I] (x y : I) :
    (D x : Operators A I) * M y = M y * D x + (if x=y then 1 else 0) := by
  by_cases h : x=y
  · subst y;rw [DM_same,ite_eq_left rfl]
  · rw [(DM h).eq,ite_eq_right h,add_zero]

def unit (a b : I) : Operators A I := M a * D b

lemma unit_M {a b c : I} (h : b ≠ c) : Commute (unit a b : Operators A I) (M c) :=
  (MM a c).mul_left (DM h)

lemma unit_D {a b c : I} (h : a ≠ c) : Commute (unit a b : Operators A I) (D c) :=
  (DM h.symm).symm.mul_left (DD b c)

lemma unit_unit {a b c d : I} (h : b ≠ c) (e : a ≠ d) :
    Commute (unit a b : Operators A I) (unit c d) := (unit_M h).mul_right (unit_D e)

lemma unit_mul [DecidableEq I] (a b c d : I) :
    (unit a b : Operators A I) * unit c d =
      (M a * M c) * (D b * D d) + (if b=c then unit a d else 0) := by
  unfold unit
  rw [←mul_assoc,mul_assoc (M a),DM_all]
  by_cases h : b=c <;> simp [h,mul_assoc,mul_add,add_mul]

lemma unit_bracket [DecidableEq I] (a b c d : I) :
    (unit a b : Operators A I) * unit c d - unit c d * unit a b =
    (if b=c then unit a d else 0) - (if d=a then unit c b else 0) := by
  rw [unit_mul,unit_mul,(MM c a).eq,(DD d b).eq]
  abel

lemma comm_shift {E : Type} [Ring E] (x y : E) (h : Commute x y) (p : Prop) [Decidable p] :
    Commute (x + if p then 1 else 0) y := by
  split
  · exact h.add_left (Commute.one_left _)
  · simpa

end Op

abbrev Ops (R J A : Type) [CommRing A] := End A (Coeff R J A)

namespace Ops
open Op

def leftY (c : J) (a : R) : Ops R J A := M (y c a) - D (u c a)
def leftD (c : J) (a : R) : Ops R J A := M (u c a)
def rightY (c : J) (a : R) : Ops R J A := M (y c a)
def rightD (c : J) (a : R) : Ops R J A := M (u c a) - D (y c a)

lemma leftYY (c d : J) (a b : R) : Commute (leftY c a : Ops R J A) (leftY d b) :=
  ((MM _ _).sub_right (DM (by simp [y,u])).symm).sub_left
    ((DM (by simp [y,u])).sub_right (DD _ _))

lemma leftDD (c d : J) (a b : R) : Commute (leftD c a : Ops R J A) (leftD d b) := MM _ _

lemma leftDY {c d : J} {a b : R} (h : u c a ≠ u d b) :
    Commute (leftD c a : Ops R J A) (leftY d b) :=
  (MM _ _).sub_right (DM h.symm).symm

lemma leftDY_same (c : J) (a : R) :
    (leftD c a : Ops R J A) * leftY c a = leftY c a * leftD c a + 1 := by
  unfold leftD leftY
  rw [mul_sub,sub_mul,(MM _ _).eq,DM_same]
  abel

lemma rightY_leftY (c d : J) (a b : R) :
    Commute (rightY c a : Ops R J A) (leftY d b) :=
  (MM _ _).sub_right (DM (by simp [y,u])).symm

lemma rightY_leftD (c d : J) (a b : R) :
    Commute (rightY c a : Ops R J A) (leftD d b) := MM _ _

lemma rightD_leftD (c d : J) (a b : R) :
    Commute (rightD c a : Ops R J A) (leftD d b) :=
  (MM _ _).sub_left (DM (by simp [y,u]))

lemma rightD_leftY (c d : J) (a b : R) :
    Commute (rightD c a : Ops R J A) (leftY d b) := by
  classical
  unfold rightD leftY
  show (_-_) * (_-_) = (_-_) * (_-_)
  simp only [mul_sub,sub_mul,DM_all]
  rw [(MM (u c a) (y d b)).eq,(DD (y c a) (u d b)).eq]
  have eq : y c a = y d b ↔ u d b = u c a := by simp [y,u,eq_comm]
  simp only [eq]
  abel

variable [DecidableEq R]

def marker (c : Option J) (a b : R) : Ops R J A :=
  unit (m c a) (m c b) + if c.isNone ∧ a=b then 1 else 0

lemma marker_leftY (c : Option J) (d : J) (a b t : R) :
    Commute (marker c a b : Ops R J A) (leftY d t) :=
  comm_shift _ _ ((unit_M (by simp [m,y])).sub_right (unit_D (by simp [m,u]))) _

lemma marker_leftD (c : Option J) (d : J) (a b t : R) :
    Commute (marker c a b : Ops R J A) (leftD d t) :=
  comm_shift _ _ (unit_M (by simp [m,u])) _

lemma marker_rightY (c : Option J) (d : J) (a b t : R) :
    Commute (marker c a b : Ops R J A) (rightY d t) :=
  comm_shift _ _ (unit_M (by simp [m,y])) _

lemma marker_rightD (c : Option J) (d : J) (a b t : R) :
    Commute (marker c a b : Ops R J A) (rightD d t) :=
  comm_shift _ _ ((unit_M (by simp [m,u])).sub_right (unit_D (by simp [m,y]))) _

lemma marker_marker {c d : Option J} (h : c ≠ d) (a b t s : R) :
    Commute (marker c a b : Ops R J A) (marker d t s) := by
  apply comm_shift
  symm
  apply comm_shift
  exact unit_unit (by simp [m,h.symm]) (by simp [m,h.symm])

lemma marker_bracket (c : Option J) (a b t s : R) :
    (marker c a b : Ops R J A) * marker c t s - marker c t s * marker c a b =
    (if b=t then marker c a s else 0) - (if s=a then marker c t b else 0) := by
  classical
  have e : (marker c a b : Ops R J A) * marker c t s - marker c t s * marker c a b =
      unit (m c a) (m c b) * unit (m c t) (m c s) -
      unit (m c t) (m c s) * unit (m c a) (m c b) := by
    unfold marker
    split_ifs <;> simp [add_mul,mul_add]
    abel
  rw [e,unit_bracket]
  by_cases hc : c.isNone = true <;> by_cases ha : a=s <;> by_cases hb : b=t <;>
    simp [marker,m,hc,ha,hb,Ne.symm,eq_comm]

end Ops
end HaefligerThurston.Pinned
