import HigherRealCEEncode
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.TensorProduct.Basic

/-! Recovering exterior chains from products in disjoint groups of
polynomial variables via the commutative algebra structure of tensors. -/

noncomputable section
namespace HaefligerThurston.Pinned.CE
open Module ExteriorAlgebra
open scoped TensorProduct

variable {A L V P F C : Type} [CommRing A] [LieRing L] [LieAlgebra A L]
    [AddCommGroup V] [Module A V] [CommRing P] [Algebra A P]
    [CommRing F] [Algebra A F] [CommRing C] [Algebra A C] {i : ℕ}

abbrev Joint (A F C : Type) [CommRing A] [CommRing F] [Algebra A F] [CommRing C]
    [Algebra A C] (i : ℕ) := (⨂[A] _ : Fin i, F) ⊗[A] C

def put (j : Fin i) : F →ₐ[A] Joint A F C i :=
  Algebra.TensorProduct.includeLeft.comp (PiTensorProduct.singleAlgHom (R:=A) (A:=fun _ : Fin i => F) j)

def store : C →ₐ[A] Joint A F C i := Algebra.TensorProduct.includeRight

lemma prod_put (x : Fin i → F) (c : C) :
    (∏ j, put (A:=A) (F:=F) (C:=C) j (x j)) * store (A:=A) (i:=i) (F:=F) c =
      PiTensorProduct.tprod A x ⊗ₜ[A] c := by
  have h : (∏ j, (PiTensorProduct.singleAlgHom (R:=A) (A:=fun _ : Fin i => F) j) (x j)) =
      PiTensorProduct.tprod A x := by
    simp only [PiTensorProduct.singleAlgHom_apply,←PiTensorProduct.tprod_prod]
    congr 1
    funext j
    rw [Finset.prod_apply,Finset.prod_eq_single j]
    · simp
    · intro k _ h;simp [h.symm]
    · simp
  simp only [put,AlgHom.comp_apply,←map_prod,h]
  simp only [store,Algebra.TensorProduct.includeLeft_apply,
    Algebra.TensorProduct.includeRight_apply,Algebra.TensorProduct.tmul_mul_tmul,one_mul,mul_one]

def wedge (h : F →ₗ[A] L) :
    (⨂[A] _ : Fin i, F) →ₗ[A] E A L :=
  PiTensorProduct.lift ((ιMulti A i).toMultilinearMap.compLinearMap fun _ => h)

def decode (pull : P →ₐ[A] Joint A F C i) (h : F →ₗ[A] L) (g : C →ₗ[A] V) :
    P →ₗ[A] Chains A L V :=
  (TensorProduct.map (wedge h) g).comp pull.toLinearMap

lemma decode_ordered (pull : P →ₐ[A] Joint A F C i)
    (field : Fin i → L →ₗ[A] P) (coeff : V →ₗ[A] P)
    (fl : L →ₗ[A] F) (cl : V →ₗ[A] C)
    (h : F →ₗ[A] L) (g : C →ₗ[A] V)
    (hl : ∀ x, h (fl x) = x) (gl : ∀ v, g (cl v) = v)
    (hf : ∀ j x, pull (field j x) = put (A:=A) (F:=F) (C:=C) j (fl x))
    (hc : ∀ v, pull (coeff v) = store (A:=A) (F:=F) (C:=C) (i:=i) (cl v))
    (x : Fin i → L) (v : V) :
    decode pull h g (ordered field coeff x v) = pure A x v := by
  simp only [decode,LinearMap.comp_apply,AlgHom.toLinearMap_apply,ordered,map_mul,map_prod,
    hf,hc,prod_put,TensorProduct.map_tmul,wedge,PiTensorProduct.lift.tprod,
    MultilinearMap.compLinearMap_apply,hl,gl]
  rfl

end HaefligerThurston.Pinned.CE
