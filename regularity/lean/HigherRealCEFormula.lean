import HigherRealCEReduce

/-! The existing Koszul formula is verified for the actual CE boundary
provided the action has the indicated normal-order form. -/

noncomputable section
namespace HaefligerThurston.Pinned.CE
open Module ExteriorAlgebra MvPolynomial Koszul
open scoped TensorProduct

variable {A N V I : Type} [CommRing A] [LieRing N] [LieAlgebra A N]
    [AddCommGroup V] [Module A V]
    [LieRingModule N (Big A I V)] [LieModule A N (Big A I V)]

def unfolded : End A (Koszul.Complex A N I V) :=
  assemble.symm.toLinearMap.comp (boundary.comp assemble.toLinearMap)

lemma assemble_d (w : Koszul.Complex A N I V) :
    assemble (unfolded w) = boundary (assemble w) :=
  LinearEquiv.apply_symm_apply _ _

omit [LieRingModule N (Big A I V)] [LieModule A N (Big A I V)] in
lemma assemble_left (x : N) (w : Koszul.Complex A N I V) :
    assemble (Koszul.left I V x w) = front x (assemble w) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add w y h k => simp only [map_add,h,k]
  | tmul t v =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add a b h k => simp only [TensorProduct.add_tmul,map_add,h,k]
    | tmul u p =>
      rw [Koszul.left,TensorProduct.map_tmul,TensorProduct.map_tmul,
        assemble,TensorProduct.assoc_tmul,TensorProduct.assoc_tmul,front_tmul]
      rfl

omit [LieRingModule N (Big A I V)] [LieModule A N (Big A I V)] in
lemma assemble_entry (u : ExteriorAlgebra A N) (p : MvPolynomial I A) (v : V) :
    assemble (entry u p v) = u ⊗ₜ[A] (p ⊗ₜ[A] v) :=
  TensorProduct.assoc_tmul _ _ _

variable [DecidableEq I] [Fintype I] (C : Coordinates A N I)

def normalFormula
    (ev : N → I → MvPolynomial I A)
    (h0 : ∀ x i, constantCoeff (ev x i) = C.u i x)
    (rest : N → V → V) (matrix : I → I → V → V)
    (law : ∀ x : N, ∀ (p : MvPolynomial I A) (v : V),
      ⁅x,p ⊗ₜ[A] v⁆ =
        (∑ i, (op (ev x i) (X i * p)) ⊗ₜ[A] v) -
        (∑ i, ∑ j, (op (pderiv j (ev x i)) p) ⊗ₜ[A] (matrix j i v)) +
        p ⊗ₜ[A] (rest x v)) :
    Koszul.Formula C V where
  d := unfolded
  sq w := by
    apply assemble.injective
    rw [assemble_d,assemble_d,square,map_zero]
  f := ev
  constant := h0
  A := fun x u => act x u
  B := rest
  matrix := matrix
  unit r p v := by
    apply assemble.injective
    rw [assemble_d,assemble_entry,boundary_scalar,map_zero]
  cons x u p v := by
    apply assemble.injective
    simp only [assemble_d,assemble_left,map_add,map_sub,map_sum,assemble_entry]
    rw [boundary_cons,diag_tmul]
    have h : action A x (p ⊗ₜ[A] v) =
        (∑ i, (op (ev x i) (X i * p)) ⊗ₜ[A] v) -
        (∑ i, ∑ j, (op (pderiv j (ev x i)) p) ⊗ₜ[A] (matrix j i v)) +
        p ⊗ₜ[A] (rest x v) := law x p v
    rw [h,TensorProduct.tmul_add,TensorProduct.tmul_sub]
    simp only [TensorProduct.tmul_sum]
    abel

end HaefligerThurston.Pinned.CE
