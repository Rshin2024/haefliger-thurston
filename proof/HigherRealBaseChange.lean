import HigherRealCEMaps
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Changing the scalar ring of the polynomial Lie algebra

If N is an extension of L from the rationals to A, then the rational
complex on L with coefficients in the A-module V identifies with the
A-complex on N with coefficients in V. We use a linear left inverse
to the extension of the letter map and a span condition on its image.
-/

noncomputable section
namespace HaefligerThurston.Pinned.CE.Extension
open Module ExteriorAlgebra
open scoped TensorProduct

variable {A L N V : Type} [CommRing A] [Algebra ℚ A] [LieRing L] [LieAlgebra ℚ L]
    [LieRing N] [LieAlgebra A N] [Module ℚ N] [IsScalarTower ℚ A N]
    [AddCommGroup V] [Module A V] [Module ℚ V] [IsScalarTower ℚ A V]
    (f : L →ₗ[ℚ] N)

def pushE (A : Type) [CommRing A] [Algebra ℚ A] [LieAlgebra A N]
    [IsScalarTower ℚ A N] (f : L →ₗ[ℚ] N) : E ℚ L →ₐ[ℚ] E A N :=
  ExteriorAlgebra.lift ℚ ⟨((ι A).restrictScalars ℚ).comp f,fun x => ι_sq_zero (f x)⟩

lemma pushE_ι (x : L) : pushE A f (ι ℚ x) = ι A (f x) :=
  ExteriorAlgebra.lift_ι_apply _ _ _ _

def push (A : Type) [CommRing A] [Algebra ℚ A] [LieAlgebra A N]
    [IsScalarTower ℚ A N] [Module A V] [IsScalarTower ℚ A V]
    (f : L →ₗ[ℚ] N) : Chains ℚ L V →ₗ[ℚ] Chains A N V :=
  TensorProduct.lift (LinearMap.mk₂ ℚ
    (fun u v => pushE A f u ⊗ₜ[A] v)
    (fun _ _ _ => by rw [map_add,TensorProduct.add_tmul])
    (fun _ _ _ => by rw [map_smul,TensorProduct.smul_tmul'])
    (fun _ _ _ => TensorProduct.tmul_add _ _ _)
    (fun _ _ _ => by rw [←TensorProduct.smul_tmul,←TensorProduct.smul_tmul']))

lemma push_tmul (x : E ℚ L) (v : V) :
    push A f (x ⊗ₜ[ℚ] v) = (pushE A f x) ⊗ₜ[A] v := by
  rw [push,TensorProduct.lift.tmul,LinearMap.mk₂_apply]

lemma push_pure {i : ℕ} (x : Fin i → L) (v : V) :
    push A f (pure ℚ x v) = pure A (f ∘ x) v := by
  rw [pure,push_tmul,pure,ιMulti_apply,ιMulti_apply,map_list_prod]
  simp [List.map_ofFn,pushE_ι,Function.comp_def]

private def gen (A L : Type) [CommRing A] [Algebra ℚ A] [LieRing L] [LieAlgebra ℚ L] :
    A ⊗[ℚ] L →ₗ[A] A ⊗[ℚ] E ℚ L :=
  LinearMap.baseChange A (ι ℚ)

private lemma gen_swap (x y : A ⊗[ℚ] L) :
    gen A L x * gen A L y + gen A L y * gen A L x = 0 := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add _ _ h k =>
    rw [map_add,add_mul,mul_add,add_add_add_comm,h,k,zero_add]
  | tmul a u =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add _ _ h k => rw [map_add,add_mul,mul_add,add_add_add_comm,h,k,zero_add]
    | tmul b v =>
      rw [gen,LinearMap.baseChange_tmul,LinearMap.baseChange_tmul,
        Algebra.TensorProduct.tmul_mul_tmul,Algebra.TensorProduct.tmul_mul_tmul,
        mul_comm b a,←TensorProduct.tmul_add,ι_add_mul_swap,TensorProduct.tmul_zero]

private lemma gen_sq (x : A ⊗[ℚ] L) : gen A L x * gen A L x = 0 := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y h k =>
    rw [map_add,add_mul,mul_add,mul_add,h,k,zero_add,add_zero,gen_swap]
  | tmul a u =>
    rw [gen,LinearMap.baseChange_tmul,Algebra.TensorProduct.tmul_mul_tmul,
      ι_sq_zero,TensorProduct.tmul_zero]

variable (r : N →ₗ[A] A ⊗[ℚ] L)

def pullE : E A N →ₐ[A] A ⊗[ℚ] E ℚ L :=
  ExteriorAlgebra.lift A ⟨(gen A L).comp r,fun x => gen_sq (r x)⟩

lemma pullE_push (hr : ∀ x, r (f x) = (1:A) ⊗ₜ[ℚ] x) (u : E ℚ L) :
    pullE r (pushE A f u) = (1:A) ⊗ₜ[ℚ] u := by
  induction u using CliffordAlgebra.left_induction with
  | algebraMap c =>
    rw [Algebra.algebraMap_eq_smul_one,map_smul,map_one,
      ←TensorProduct.smul_tmul,←TensorProduct.smul_tmul']
    rw [←IsScalarTower.algebraMap_smul A c (1 : E A N),map_smul,map_one,
      IsScalarTower.algebraMap_smul]
    rfl
  | add _ _ h k => rw [map_add,map_add,h,k,TensorProduct.tmul_add]
  | ι_mul u x h =>
    rw [map_mul,pushE_ι,map_mul,h,pullE,ExteriorAlgebra.lift_ι_apply,LinearMap.comp_apply,
      hr,gen,LinearMap.baseChange_tmul,Algebra.TensorProduct.tmul_mul_tmul,one_mul]

def pull : Chains A N V →ₗ[ℚ] Chains ℚ L V :=
  (TensorProduct.comm ℚ V (E ℚ L)).toLinearMap.comp
    (((TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ A A V (E ℚ L)).toLinearMap.comp
      ((TensorProduct.comm A _ V).toLinearMap.comp
        (TensorProduct.map (pullE r).toLinearMap LinearMap.id))).restrictScalars ℚ)

lemma pull_push (hr : ∀ x, r (f x) = (1:A) ⊗ₜ[ℚ] x) (z : Chains ℚ L V) :
    pull r (push A f z) = z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add _ _ h k => rw [map_add,map_add,h,k]
  | tmul u v =>
    rw [push_tmul,pull]
    simp only [LinearMap.comp_apply,LinearMap.restrictScalars_apply,LinearEquiv.coe_coe,
      TensorProduct.map_tmul,AlgHom.toLinearMap_apply,LinearMap.id_apply,pullE_push f r hr,
      TensorProduct.comm_tmul,TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul,one_smul]

lemma injective (hr : ∀ x, r (f x) = (1:A) ⊗ₜ[ℚ] x) :
    Function.Injective (push (V:=V) A f) :=
  Function.LeftInverse.injective (pull_push f r hr)

end HaefligerThurston.Pinned.CE.Extension
