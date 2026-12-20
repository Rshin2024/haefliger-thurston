import KoszulAction

/-! The polynomial order bound and its constant term in normal coordinates. -/
noncomputable section
namespace HaefligerThurston.Koszul
open MvPolynomial
variable {R I : Type} [CommRing R] [DecidableEq I]

lemma diff_order (i : I) {n : ℕ} {p : MvPolynomial I R} (hp : p ∈ polyLT R I (n+1)) :
    pderiv i p ∈ polyLT R I n := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨l,h,rfl⟩ := hp
    exact polyLT_mono (Nat.le_of_lt_succ h) (pderiv_symbol i l)
  | zero => rw [map_zero];exact Submodule.zero_mem _
  | add _ _ _ _ h k => rw [map_add];exact Submodule.add_mem _ h k
  | smul r x _ h =>
    rw [show pderiv i (r • x) = r • (pderiv i) x from
      map_smul (pderiv i).toLinearMap r x]
    exact Submodule.smul_mem _ _ h

lemma op_product (a b p : MvPolynomial I R) : op (a*b) p = op a (op b p) := by
  rw [map_mul];rfl

lemma op_order (a : MvPolynomial I R) {n : ℕ} {p : MvPolynomial I R}
    (hp : p ∈ polyLT R I n) : op a p ∈ polyLT R I n := by
  induction a using MvPolynomial.induction_on with
  | C c => rw [op_const];exact Submodule.smul_mem _ _ hp
  | add a b h k =>
    rw [map_add,LinearMap.add_apply];exact Submodule.add_mem _ h k
  | mul_X a i h =>
    rw [mul_comm, op_product, op_X]
    exact Submodule.neg_mem _ (diff_order i (polyLT_mono (Nat.le_succ n) h))

lemma op_drop (a : MvPolynomial I R) {n : ℕ} {p : MvPolynomial I R}
    (hp : p ∈ polyLT R I (n+1)) :
    op a p - constantCoeff a • p ∈ polyLT R I n := by
  induction a using MvPolynomial.induction_on with
  | C c => rw [op_const,constantCoeff_C,sub_self]; exact Submodule.zero_mem _
  | add a b h k =>
    rw [map_add,map_add,LinearMap.add_apply,add_smul,add_sub_add_comm]
    exact Submodule.add_mem _ h k
  | mul_X a i _ =>
    rw [mul_comm, op_product,op_X,map_mul,constantCoeff_X,zero_mul,zero_smul,sub_zero]
    exact Submodule.neg_mem _ (diff_order i (op_order a hp))

lemma op_leading (a : MvPolynomial I R) (i : I) {n : ℕ} {p : MvPolynomial I R}
    (hp : p ∈ polyLT R I n) :
    op a (X i * p) - constantCoeff a • (X i * p) ∈ polyLT R I n :=
  op_drop a (polyLT_raise hp i)

lemma op_scalar (a : MvPolynomial I R) : op a 1 = C (constantCoeff a) := by
  induction a using MvPolynomial.induction_on with
  | C c => rw [op_const,constantCoeff_C,Algebra.smul_def,mul_one];rfl
  | add a b h k => rw [map_add, LinearMap.add_apply,h,k,map_add,map_add]
  | mul_X a i h =>
    rw [mul_comm, op_product,op_X,h]
    simp

lemma op_linear (a : MvPolynomial I R) (i : I) :
    op a (X i) = C (constantCoeff a) * X i - C (constantCoeff (pderiv i a)) := by
  induction a using MvPolynomial.induction_on with
  | C c => rw [op_const,constantCoeff_C,Algebra.smul_def]; simp
  | add a b h k =>
    simp only [map_add,LinearMap.add_apply,h,k,add_mul]
    abel
  | mul_X a j h =>
    rw [op_product,op_X]
    by_cases e : i=j
    · subst j
      simp [op_scalar]
    · rw [pderiv_X_of_ne e,neg_zero,map_zero]
      simp [pderiv_X_of_ne (Ne.symm e)]

lemma anchor (a : MvPolynomial I R) (i : I) (h : constantCoeff a = 0) :
    op a (X i) = -C (constantCoeff (pderiv i a)) := by
  rw [op_linear,h,map_zero,zero_mul,zero_sub]

end HaefligerThurston.Koszul
