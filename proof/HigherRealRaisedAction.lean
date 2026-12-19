import HigherRealRaised

/-! The action in separated normal order, and the negative trace on
the degree-zero anchor symbols. -/

noncomputable section
namespace HaefligerThurston.Pinned.Raised
open Module MvPolynomial
open scoped TensorProduct
variable {R J A : Type} [CommRing A] [Fintype R] [DecidableEq R]
    [Fintype J] (τ : Option J → Aˣ)

lemma apply_normal (x : Positive R A) (p : MvPolynomial R A) (v : Marked R τ) :
    ⁅x,p ⊗ₜ[A] v⁆ =
    (∑ a, Koszul.op (atTime (τ none : A) (x.val a)) (X a * p) ⊗ₜ[A] v) -
    (∑ a, ∑ b, Koszul.op (pderiv b (atTime (τ none : A) (x.val a))) p ⊗ₜ[A] Marked.E τ a b v) +
      p ⊗ₜ[A] Marked.other τ x v := by
  change rho τ x (p ⊗ₜ[A] v) = _
  simp only [rho,LinearMap.add_apply,Cell.rho_apply,Cell.T,Cell.J,cell,rem,jac,Matrix.of_apply,
    LinearMap.sub_apply,LinearMap.sum_apply,LinearMap.comp_apply,AlgHom.toLinearMap_apply,
    AlgHom.comp_apply,End.mul_apply,first_apply,second_apply,time_partial,Op.M_apply]

omit [Fintype J] in
lemma at_jac (f : K R (τ none : A)) (a b : R) :
    (Ops.cell τ none).L (jac f.val a b) =
      algebraMap A (Ops R J A) (constantCoeff (pderiv b (atTime (τ none : A) (f.val a)))) := by
  rw [←time_partial,origin_time]
  rfl

omit [Fintype J] in
lemma marker_none (a b : R) (v : Marked R τ) :
    Ops.marker none a b v.val = (Marked.E τ a b v).val + (if a=b then v.val else 0) := by
  rw [Marked.E_apply,Ops.marker,LinearMap.add_apply]
  by_cases h : a=b <;> simp [h]

omit [Fintype J] in
lemma anchor_J (f : K R (τ none : A)) (v : Marked R τ) :
    (Ops.cell τ none).J (jac f.val) v.val =
    (∑ a, ∑ b, constantCoeff (pderiv b (atTime (τ none : A) (f.val a))) • (Marked.E τ a b v).val)
      + ∑ a, constantCoeff (pderiv a (atTime (τ none : A) (f.val a))) • v.val := by
  have h (a b : R) : (Ops.cell (R:=R) τ none).B a b v.val =
      (Marked.E τ a b v).val + (if a=b then v.val else 0) := marker_none τ a b v
  simp only [Cell.J,LinearMap.sum_apply,End.mul_apply,at_jac,Module.algebraMap_end_apply,h,
    smul_add,smul_ite,smul_zero,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true]

lemma pinned_action (f : K R (τ none : A)) (v : Marked R τ) :
    ⁅f,v⁆ =
    -(∑ a, constantCoeff (pderiv a (atTime (τ none : A) (f.val a))) • v) -
    (∑ a, ∑ b, constantCoeff (pderiv b (atTime (τ none : A) (f.val a))) • Marked.E τ a b v) +
      Marked.other τ (Positive.ofPinned (τ none) f) v := by
  have h0 : (Ops.cell τ none).T f.val = 0 := by
    simp only [Ops.cell,Cell.T,Ops.U,mul_zero,Finset.sum_const_zero]
  apply Subtype.ext
  rw [Marked.act,Ops.others_pinned,LinearMap.add_apply,Cell.rho_apply,h0,
    LinearMap.sub_apply,LinearMap.zero_apply,anchor_J]
  simp only [Submodule.coe_add,Submodule.coe_sub,Submodule.coe_neg,Submodule.coe_sum,
    Submodule.coe_smul,Marked.other_apply]
  abel

omit [Fintype J] [Fintype R] [DecidableEq R] in
lemma tensor_constant {V : Type} [AddCommGroup V] [Module A V] (a : A) (v : V) :
    (C a : MvPolynomial R A) ⊗ₜ[A] v = (1 : MvPolynomial R A) ⊗ₜ[A] (a • v) := by
  rw [←TensorProduct.smul_tmul,Algebra.smul_def,mul_one,algebraMap_eq]

lemma compatible (f : K R (τ none : A)) (v : Marked R τ) :
    CE.includeCoeff (A:=A) R ⁅f,v⁆ = ⁅Positive.ofPinned (τ none) f,CE.includeCoeff (A:=A) R v⁆ := by
  have he (a : R) : constantCoeff (atTime (τ none : A) (f.val a)) = 0 := by
    rw [origin_time,K.origin]
  change (1 : MvPolynomial R A) ⊗ₜ[A] ⁅f,v⁆ =
    ⁅Positive.ofPinned (τ none) f,(1 : MvPolynomial R A) ⊗ₜ[A] v⁆
  rw [apply_normal,pinned_action]
  have h (a : R) : (Positive.ofPinned (τ none) f).val a = f.val a := rfl
  simp only [h,mul_one,Koszul.anchor _ _ (he _),Koszul.op_scalar,TensorProduct.neg_tmul,
    tensor_constant,Finset.sum_neg_distrib,TensorProduct.tmul_sub,TensorProduct.tmul_neg,
    TensorProduct.tmul_add,TensorProduct.tmul_sum]

end HaefligerThurston.Pinned.Raised
