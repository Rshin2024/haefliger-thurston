import HigherRealCorridor

/-! The actual single-slot Weyl system of supported Laurent coefficients.
At scale b the central shift is multiplication by T^b. -/

noncomputable section
namespace HaefligerThurston.WeightedJets
open Module LaurentPolynomial Pinned.External

variable {A R : Type} [CommRing A] [Algebra ℚ A] [DecidableEq R]
    {B : Chart R A} {I : Ideal A}

def multiply (I : Ideal A) (p : Series A) : End ℚ (supported I) :=
  (LinearMap.mulLeft ℚ p).restrict (fun _ h => (seriesIdeal I).mul_mem_left p h)

def derivative (h : Jets.Stable B I) (a : R) : End ℚ (supported I) :=
  (chart B).d a |>.toLinearMap.restrict (series_stable h a)

lemma mul_value (p : Series A) (v : supported I) : (multiply I p v).val = p*v.val := rfl

lemma d_value (h : Jets.Stable B I) (a : R) (v : supported I) :
    (derivative h a v).val = (chart B).d a v.val := rfl

lemma multiply_commute (I : Ideal A) (p q : Series A) :
    Commute (multiply I p) (multiply I q) :=
  LinearMap.ext fun v => Subtype.ext (mul_left_comm p q v.val)

def shift (I : Ideal A) (b : ℤ) : (End ℚ (supported I))ˣ where
  val := multiply I (T b)
  inv := multiply I (T (-b))
  val_inv := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    rw [End.mul_apply,mul_value,mul_value,←mul_assoc,←T_add,add_neg_cancel,T_zero,
      one_mul,End.one_apply]
  inv_val := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    rw [End.mul_apply,mul_value,mul_value,←mul_assoc,←T_add,neg_add_cancel,T_zero,
      one_mul,End.one_apply]

def system (h : Jets.Stable B I) (b : ℤ) : Single R (supported I) where
  X i := multiply I ((chart B).coord i.2)
  D i := derivative h i.2
  T _ := shift I b
  XX _ _ := multiply_commute _ _ _
  DD i j := LinearMap.ext fun v => Subtype.ext ((chart B).commute i.2 j.2 v.val)
  TT _ _ := Commute.refl _
  XT _ _ := multiply_commute _ _ _
  DT i _ := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change extend (B.d i.2) (T b*v.val) = T b * extend (B.d i.2) v.val
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,extend_T,mul_zero,add_zero]
  DX i j := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    rw [LinearMap.sub_apply,Submodule.coe_sub,End.mul_apply,End.mul_apply,d_value,
      mul_value,mul_value,d_value,Derivation.leibniz,smul_eq_mul,smul_eq_mul,
      add_sub_cancel_left,(chart B).onCoord]
    have hi : i=j ↔ i.2=j.2 := ⟨fun e => by rw [e],fun e => Prod.ext (Subsingleton.elim _ _) e⟩
    by_cases he : i=j
    · rw [ite_eq_left he,ite_eq_left (hi.mp he),mul_one,End.one_apply]
    · rw [ite_eq_right he,ite_eq_right (mt hi.mpr he),mul_zero,LinearMap.zero_apply];rfl

def levels (I : Ideal A) : Filtration (supported I) where
  level _ r := (lower A r).comap (supported I).subtype
  lower _ _ _ h := fun _ hv => lower_mono h hv

lemma control (h : Jets.Stable B I) : (levels I).Control (system h) where
  coord a := by
    intro b hb r v hv
    rw [zero_mul,sub_zero]
    exact lower_const (B.coord a) (show v.val ∈ lower A r from hv)
  deriv a := by
    intro b hb r v hv
    rw [zero_mul,sub_zero]
    exact lower_map (B.d a).toLinearMap (show v.val ∈ lower A r from hv)
  pos := by
    intro b hb r v hv
    exact lower_mono (show r-1*b ≤ b+r by omega)
      (lower_mul (lower_T b) (show v.val ∈ lower A r from hv))
  neg := by
    intro b _ r v hv
    rw [show r-1*b = -b+r by omega]
    exact lower_mul (lower_T (-b)) (show v.val ∈ lower A r from hv)

end HaefligerThurston.WeightedJets
