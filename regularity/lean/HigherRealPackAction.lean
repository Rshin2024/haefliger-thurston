import HigherRealRead

/-! Writing the unpinned Lie derivative in the packed coefficient
ring, in a form indexed uniformly by all p cells. -/
noncomputable section
namespace HaefligerThurston.Pinned.Pack
open Module MvPolynomial Universal
open scoped TensorProduct

variable {R J A : Type} [CommRing A] [DecidableEq R] (τ : Option J → Aˣ)

def space : Option J → Scalar R A →ₐ[A] End A (P R J A)
  | none => (End.rTensorAlgHom A (MvPolynomial R A) (Coeff R J A)).comp
      (Koszul.op.comp (atTime (τ none : A)))
  | some c => (End.lTensorAlgHom A (Coeff R J A) (MvPolynomial R A)).comp
      (Ops.L τ (some c))

lemma space_none (q : Scalar R A) (p : MvPolynomial R A) (w : Coeff R J A) :
    space τ none q (p ⊗ₜ[A] w) =
      Koszul.op (atTime (τ none : A) q) p ⊗ₜ[A] w := LinearMap.rTensor_tmul _ _ _ _

lemma space_some (c : J) (q : Scalar R A) (p : MvPolynomial R A) (w : Coeff R J A) :
    space τ (some c) q (p ⊗ₜ[A] w) =
      p ⊗ₜ[A] Ops.L τ (some c) q w := LinearMap.lTensor_tmul _ _ _ _

def direction (c : Option J) (a b : R) : End A (P R J A) :=
  LinearMap.lTensor (MvPolynomial R A) (Op.unit (m c a) (m c b))

omit [DecidableEq R] in
lemma direction_pair (c : Option J) (a b : R) (p : MvPolynomial R A) (w : Coeff R J A) :
    direction c a b (p ⊗ₜ[A] w) =
      p ⊗ₜ[A] Op.unit (m c a) (m c b) w := LinearMap.lTensor_tmul _ _ _ _

variable [Fintype R]

def form (c : Option J) (x : Vec R A) : End A (P R J A) :=
  (∑ a, space τ c (x a) * LinearMap.mulLeft A (symbol (c,a))) -
    ∑ a, ∑ b, space τ c (pderiv (some b) (x a)) * direction c a b

lemma form_apply (c : Option J) (x : Vec R A) (p : P R J A) :
    form τ c x p =
    (∑ a, space τ c (x a) (symbol (c,a)*p)) -
    ∑ a, ∑ b, space τ c (pderiv (some b) (x a)) (direction c a b p) := by
  simp only [form,LinearMap.sub_apply,LinearMap.sum_apply,End.mul_apply,LinearMap.mulLeft_apply]

lemma form_some (c : J) (x : Positive R A) (p : MvPolynomial R A) (w : Coeff R J A) :
    form τ (some c) x.val (p ⊗ₜ[A] w) = p ⊗ₜ[A] (Ops.ordinary τ c).rho x w := by
  rw [form_apply,Cell.rho_apply]
  simp only [symbol,base_apply,Algebra.TensorProduct.tmul_mul_tmul,one_mul,direction_pair,
    space_some,Ops.ordinary,Cell.T,Cell.J,jac,Matrix.of_apply,Ops.leftD,Ops.marker,
    Option.isNone_some,Bool.false_eq_true,false_and,ite_false,add_zero,
    LinearMap.sub_apply,LinearMap.sum_apply,End.mul_apply,Op.M_apply,TensorProduct.tmul_sub,
    TensorProduct.tmul_sum]

lemma form_none (x : Positive R A) (p : MvPolynomial R A) (v : Marked R τ) :
    form τ none x.val (p ⊗ₜ[A] v.val) =
    forget τ ((∑ a, Koszul.op (atTime (τ none : A) (x.val a)) (X a * p) ⊗ₜ[A] v) -
    ∑ a, ∑ b, Koszul.op (pderiv b (atTime (τ none : A) (x.val a))) p ⊗ₜ[A] Marked.E τ a b v) := by
  rw [form_apply]
  simp only [symbol,eta_apply,Algebra.TensorProduct.tmul_mul_tmul,one_mul,direction_pair,
    space_none,map_sub,map_sum,forget_pair,Marked.E_apply,time_partial]

variable [Fintype J]

lemma forget_lie (x : Positive R A) (v : Raised R τ) :
    forget τ ⁅x,v⁆ = ∑ c, form τ c x.val (forget τ v) := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | add v w h k => simp only [lie_add,map_add,Finset.sum_add_distrib,h,k]
  | tmul p v =>
    rw [Raised.apply_normal,map_add,Fintype.sum_option,forget_pair τ p v,form_none]
    congr 1
    rw [forget_pair,Marked.other_apply,Ops.others,LinearMap.sum_apply,LinearMap.sum_apply,TensorProduct.tmul_sum]
    exact Finset.sum_congr rfl fun c _ => (form_some τ c x p _).symm

variable [DecidableEq J] [CharZero A] [IsDomain A]

lemma component_direction (κ : Direction R J) (c : Option J) (a b : R) (v : Raised R τ) :
    read κ (A:=A) (direction c a b (forget τ v)) =
      if κ c = a then component τ (Function.update κ c b) v else 0 := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | add v w h k => rw [map_add,map_add,map_add,h,k,map_add];split <;> simp
  | tmul p v =>
    rw [component,LinearMap.comp_apply,forget_pair,direction_pair,read_pair,read_unit,
      AlgHom.toLinearMap_apply,read_pair]
    split <;> simp

end HaefligerThurston.Pinned.Pack
