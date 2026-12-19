import HigherRealLaurentAction

/-! Evaluation of the positive-current polynomial field, including the
positive lower-edge bound and the mixed bracket with supported fields. -/

noncomputable section
namespace HaefligerThurston.WeightedJets
open Module LaurentPolynomial Pinned Pinned.External

variable {A R : Type} [CommRing A] [Algebra ℚ A] [DecidableEq R]
    (B : Chart R A) (b : ℤ)

def values : Scalar R ℚ →ₐ[ℚ] Series A :=
  MvPolynomial.aeval fun i => match i with
    | none => T b
    | some a => C (B.coord a)

lemma values_t : values B b (MvPolynomial.X none) = T b := MvPolynomial.aeval_X _ _
lemma values_x (a : R) : values B b (MvPolynomial.X (some a)) = C (B.coord a) :=
  MvPolynomial.aeval_X _ _
lemma values_C (r : ℚ) : values B b (MvPolynomial.C r) = algebraMap ℚ (Series A) r :=
  MvPolynomial.aeval_C _ _

lemma values_deriv (a : R) (p : Scalar R ℚ) :
    (chart B).d a (values B b p) = values B b (MvPolynomial.pderiv (some a) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => rw [values_C,Derivation.map_algebraMap,MvPolynomial.pderiv_C,map_zero]
  | add p q h k => rw [map_add,map_add,h,k,map_add,map_add]
  | mul_X p j h =>
    have he : (chart B).d a (values B b (MvPolynomial.X j)) =
        values B b (MvPolynomial.pderiv (some a) (MvPolynomial.X j)) := by
      cases j with
      | none =>
        rw [values_t,MvPolynomial.pderiv_X_of_ne (by simp),map_zero]
        exact extend_T _ _
      | some d =>
        rw [values_x,chart]
        by_cases e : a=d
        · subst d
          rw [extend_C,B.onCoord,ite_eq_left rfl,map_one,MvPolynomial.pderiv_X_self,map_one]
        · rw [extend_C,B.onCoord,ite_eq_right e,map_zero,
            MvPolynomial.pderiv_X_of_ne (by simp [Ne.symm e]),map_zero]
    rw [map_mul,Derivation.leibniz,smul_eq_mul,smul_eq_mul,h,he,MvPolynomial.pderiv_mul,
      map_add,map_mul,map_mul]
    ring

lemma values_lower (hb : 0 ≤ b) (p : Scalar R ℚ) : values B b p ∈ lower A 0 := by
  induction p using MvPolynomial.induction_on with
  | C c => rw [values_C];exact lower_C _
  | add _ _ h k => rw [map_add];exact Submodule.add_mem _ h k
  | mul_X p j h =>
    rw [map_mul]
    have hx : values B b (MvPolynomial.X j) ∈ lower A 0 := by
      cases j
      · rw [values_t];exact lower_mono hb (lower_T _)
      · rw [values_x];exact lower_C _
    simpa only [zero_add] using lower_mul h hx

lemma values_positive (hb : 0 ≤ b) (p : Scalar R ℚ) :
    values B b (positive p) ∈ lower A b := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [positive_apply,atTime,MvPolynomial.aeval_C,MvPolynomial.algebraMap_eq,
      MvPolynomial.rename_C,sub_self,map_zero]
    exact Submodule.zero_mem _
  | add _ _ h k => rw [map_add,map_add];exact Submodule.add_mem _ h k
  | mul_X p j h =>
    cases j with
    | none =>
      have he : positive (p * MvPolynomial.X none) = p * MvPolynomial.X none := by
        simp [positive_apply,atTime]
      rw [he,map_mul,values_t]
      simpa only [zero_add] using lower_mul (values_lower B b hb p) (lower_T b)
    | some a =>
      have he : positive (p * MvPolynomial.X (some a)) =
          positive p * MvPolynomial.X (some a) := by
        simp [positive_apply,atTime,sub_mul]
      rw [he,map_mul,values_x,mul_comm]
      exact lower_const _ h

variable {I : Ideal A} (h : Jets.Stable B I)

include h in
lemma operator_values (p : Scalar R ℚ) (v : supported I) :
    ((system h b).poly none p v).val = values B b p * v.val := by
  induction p using MvPolynomial.induction_on generalizing v with
  | C c =>
    rw [Universal.System.poly_C,Submodule.coe_smul_of_tower,values_C,Algebra.smul_def]
  | add x y h k =>
    rw [map_add,LinearMap.add_apply,Submodule.coe_add,h,k,map_add,add_mul]
  | mul_X p j ih =>
    rw [map_mul,End.mul_apply,ih,map_mul,mul_assoc]
    cases j with
    | none => rw [Universal.System.poly_X,values_t];rfl
    | some a => rw [Universal.System.poly_X,values_x];rfl

variable [Fintype R]

def evaluated : Positive R ℚ →ₗ[ℚ] R → Series A :=
  ((values B b).toLinearMap.compLeft R).comp (pinned R (0:ℚ)).subtype

omit [Fintype R] in
lemma evaluated_apply (f : Positive R ℚ) (a : R) : evaluated B b f a = values B b (f.val a) := rfl

lemma evaluated_lie (f g : Positive R ℚ) :
    evaluated B b ⁅f,g⁆ = vfBracket (chart B) (evaluated B b f) (evaluated B b g) := by
  funext a
  simp only [evaluated_apply,K.bracket,br,transport,vfBracket,act,values_deriv,
    map_sub,map_sum,map_mul]

lemma mixed (f : Positive R ℚ) (v : R → supported I) :
    vfBracket (chart B) (evaluated B b f) (fun a => (v a).val) =
      fun a => (fieldAction (system h b) f v a).val := by
  funext a
  have hd (j : R) : ((system h b).D (none,j) (v a)).val = (chart B).d j (v a).val := rfl
  have ht (j : R) : (v j).val * values B b (MvPolynomial.pderiv (some j) (f.val a)) =
      values B b (MvPolynomial.pderiv (some j) (f.val a)) * (v j).val := mul_comm _ _
  simp only [vfBracket,act,evaluated_apply,values_deriv,fieldAction,Submodule.coe_sub,
    Submodule.coe_sum,operator_values,hd,ht]

lemma current_lower (hb : 1 ≤ b) (f : Positive R ℚ) :
    assemble B (evaluated B b f) ∈ (weights B).lower b := by
  apply assemble_lower
  intro a
  have h := values_positive B b (by omega) (f.val a)
  rw [positive_apply,f.time,map_zero,sub_zero] at h
  exact h

end HaefligerThurston.WeightedJets
