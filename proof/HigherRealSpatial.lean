import HigherRealSelector

/-! The two right Weyl operations on the ordered CE embedding. -/

noncomputable section
namespace HaefligerThurston.Pinned.Symbols
open Module MvPolynomial HigherReal

variable {R J A : Type} [CommRing A] {i k : ℕ} (μ : DualLabels J ≃ Fin k)

def baseVar (x : CoeffVar R J) : FullLabel J i k × R := (baseLabel μ x.1,x.2)

lemma baseVar_inj : Function.Injective (baseVar (R:=R) (i:=i) μ) := by
  rintro ⟨b,t⟩ ⟨c,u⟩ h
  cases b <;> cases c <;> simp [baseVar,baseLabel] at h ⊢ <;> exact h

lemma base_X (x : CoeffVar R J) :
    base μ (i:=i) (A:=A) (X x) = X (baseVar μ x) := aeval_X _ _

lemma base_C (c : A) :
    base μ (i:=i) (R:=R) (C c) = C (C c) := aeval_C _ _

lemma base_partial (x : CoeffVar R J) (v : Coeff R J A) :
    pderiv (baseVar μ x) (base μ (i:=i) (A:=A) v) =
      base μ (A:=A) (pderiv x v) := by
  induction v using MvPolynomial.induction_on with
  | C c => rw [base_C,pderiv_C,pderiv_C,map_zero]
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p s hp =>
    have he : pderiv (baseVar μ x) (base μ (i:=i) (A:=A) (X s)) =
        base μ (A:=A) (pderiv x (X s)) := by
      rw [base_X]
      by_cases h : s=x
      · subst s;rw [pderiv_X_self,pderiv_X_self,map_one]
      · rw [pderiv_X_of_ne ((baseVar_inj μ).ne h),pderiv_X_of_ne h,map_zero]
    rw [map_mul,pderiv_mul,pderiv_mul,hp,he,map_add,map_mul,map_mul]

lemma field_X (j : Fin i) (x : Option R ⊕ R) :
    field (k:=k) (J:=J) (A:=A) j (X x) = place j x := aeval_X _ _

lemma field_C (j : Fin i) (c : A) :
    field (k:=k) (J:=J) (A:=A) (R:=R) j (C c) = C (C c) := aeval_C _ _

lemma field_partial (x : CoeffVar R J) (j : Fin i) (w : FieldPoly R A) :
    pderiv (baseVar μ x) (field (k:=k) (J:=J) (A:=A) j w) = 0 := by
  induction w using MvPolynomial.induction_on with
  | C c => rw [field_C,pderiv_C]
  | add p q hp hq => rw [map_add,map_add,hp,hq,zero_add]
  | mul_X p z hp =>
    rw [map_mul,pderiv_mul,hp,zero_mul,zero_add,field_X]
    rcases x with ⟨x,t⟩
    rcases z with ((_|a)|a) <;> cases x <;>
      simp [place,baseVar,baseLabel]

variable [Fintype R] (τ : Option J → Aˣ)

def motion (f : Fin i → K R (τ none : A)) : Symbols R J A i k :=
  ∏ j, moving (τ none) j (f j)

lemma motion_partial (x : CoeffVar R J) (f : Fin i → K R (τ none : A)) :
    pderiv (baseVar μ x) (motion (k:=k) τ f) = 0 := by
  rw [motion,HigherReal.deriv_prod]
  simp only [moving,LinearMap.comp_apply,AlgHom.toLinearMap_apply,field_partial,
    mul_zero,Finset.sum_const_zero]

def rightY (a : R) (c : J) : End A (Symbols R J A i k) :=
  LinearMap.mulLeft A (X (coordinate c,a))

def rightD (a : R) (c : J) : End A (Symbols R J A i k) :=
  LinearMap.mulLeft A (X (.inr (.inl (μ (.inl c))),a)) -
    (pderiv (coordinate c,a)).toLinearMap.restrictScalars A

lemma ordered_eq (f : Fin i → K R (τ none : A)) (v : Marked R τ) :
    CE.ordered (moving (τ none)) (Marked.encode τ μ) f v =
      motion τ f * base μ (A:=A) v.val := rfl

omit [Fintype R] in
lemma base_rightY (a : R) (c : J) (v : Coeff R J A) :
    base μ (A:=A) (i:=i) (Ops.rightY c a v) = rightY a c (base μ (A:=A) v) := by
  rw [Ops.rightY,Op.M_apply]
  rw [map_mul,base_X]
  rfl

omit [Fintype R] in
lemma base_rightD (a : R) (c : J) (v : Coeff R J A) :
    base μ (A:=A) (i:=i) (Ops.rightD c a v) = rightD μ a c (base μ (A:=A) v) := by
  rw [Ops.rightD,LinearMap.sub_apply,Op.M_apply,Op.D_apply]
  rw [map_sub,map_mul,base_X,←base_partial]
  rfl

omit [Fintype R] in
lemma rightY_mul (a : R) (c : J) (p v : Symbols R J A i k) :
    rightY a c (p*v) = p * rightY a c v := mul_left_comm _ _ _

lemma rightD_mul (a : R) (c : J) (f : Fin i → K R (τ none : A)) (v : Symbols R J A i k) :
    rightD μ a c (motion τ f*v) = motion τ f * rightD μ a c v := by
  change X _ * _ - pderiv (baseVar μ (y c a)) (motion τ f*v) =
    _ * (X _ * v - pderiv (baseVar μ (y c a)) v)
  rw [pderiv_mul,motion_partial,zero_mul,zero_add,mul_sub,mul_left_comm]

lemma ordered_rightY (a : R) (c : J) (f : Fin i → K R (τ none : A)) (v : Marked R τ) :
    CE.ordered (moving (τ none)) (Marked.encode τ μ) f (Marked.rightY τ a c v) =
      rightY a c (CE.ordered (moving (τ none)) (Marked.encode τ μ) f v) := by
  rw [ordered_eq,ordered_eq,rightY_mul,←base_rightY]
  rfl

lemma ordered_rightD (a : R) (c : J) (f : Fin i → K R (τ none : A)) (v : Marked R τ) :
    CE.ordered (moving (τ none)) (Marked.encode τ μ) f (Marked.rightD τ a c v) =
      rightD μ a c (CE.ordered (moving (τ none)) (Marked.encode τ μ) f v) := by
  rw [ordered_eq,ordered_eq,rightD_mul,←base_rightD]
  rfl

end HaefligerThurston.Pinned.Symbols
