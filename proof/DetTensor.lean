import DetSymmetric
import Mathlib.LinearAlgebra.PiTensorProduct.Dual
import Mathlib.LinearAlgebra.Contraction

/-!
# Positive determinant subrepresentations

Contraction of the actual tensor product of dual factors with vector slots
is injective. Transporting the diagonal action through this contraction gives
the intertwiner equation of the symmetric-algebra obstruction.
-/

noncomputable section

namespace HaefligerThurston.Determinant
open Module TensorProduct

variable {K V W I J : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K V] [Fintype I]

/-- Dual tensor factors paired with multilinear arguments. -/
def contract :
    ((⨂[K] _ : I, Dual K V) ⊗[K] W) ≃ₗ[K] MultilinearMap K (fun _ : I => V) W := by
  classical
  let b := Basis.piTensorProduct (fun _ : I => finBasis K V)
  exact TensorProduct.congr (PiTensorProduct.dualDistribEquiv (M := fun _ : I => V))
    (LinearEquiv.refl K W) ≪≫ₗ dualTensorHomEquivOfBasis b ≪≫ₗ PiTensorProduct.lift.symm

theorem contract_tmul (q : ⨂[K] _ : I, Dual K V) (w : W) (v : I → V) :
    contract (q ⊗ₜ[K] w) v =
      PiTensorProduct.dualDistrib q (PiTensorProduct.tprod K v) • w := by
  unfold contract
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
    PiTensorProduct.lift_symm, LinearMap.compMultilinearMap_apply,
    dualTensorHomEquivOfBasis_apply, dualTensorHom_apply]
  rfl

theorem contract_pure (f : I → Dual K V) (w : W) (v : I → V) :
    contract (PiTensorProduct.tprod K f ⊗ₜ[K] w) v =
      (∏ i, f i (v i)) • w := by
  rw [contract_tmul, PiTensorProduct.dualDistrib_apply]

/-- Pullback on every dual slot is precomposition on the vector arguments. -/
theorem contract_map (T : I → V →ₗ[K] V) (A : W →ₗ[K] W)
    (t : (⨂[K] _ : I, Dual K V) ⊗[K] W) (v : I → V) :
    contract (TensorProduct.map (PiTensorProduct.map (fun i => (T i).dualMap)) A t) v =
      A (contract t (fun i => T i (v i))) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add t u ht hu => simp [ht, hu]
  | tmul q w =>
    induction q using PiTensorProduct.induction_on with
    | add q r hq hr => simp only [add_tmul, map_add, add_apply, hq, hr]
    | smul_tprod c f =>
      simp only [← TensorProduct.smul_tmul', map_smul, smul_apply, TensorProduct.map_tmul,
        PiTensorProduct.map_tprod, contract_pure, LinearMap.dualMap_apply]

/-- The mixed tensor representation with I dual slots and J polynomial
columns. The number of dual slots is unrestricted. -/
abbrev MixedTensor (K V I J : Type*) [Field K] [AddCommGroup V] [Module K V] :=
  (⨂[K] _ : I, Dual K V) ⊗[K] SymmetricAlgebra K (J → V)

/-- Contragredient on the dual slots and ordinary action on the generators
of the symmetric algebra. -/
def glAction (I J : Type*) (g : V ≃ₗ[K] V) :
    MixedTensor K V I J →ₗ[K] MixedTensor K V I J :=
  TensorProduct.map (PiTensorProduct.map (fun _ => g.symm.toLinearMap.dualMap))
    (symmetricMap (g.toLinearMap.compLeft J)).toLinearMap

theorem contract_glAction (g : V ≃ₗ[K] V)
    (t : MixedTensor K V I J) (v : I → V) :
    contract (glAction I J g t) (fun i => g (v i)) =
      symmetricMap (g.toLinearMap.compLeft J) (contract t v) := by
  unfold glAction
  rw [contract_map]
  simp

/-- The action on one dual slot before incorporating the minus sign. -/
def pullSlot [DecidableEq I] (i : I) (T : V →ₗ[K] V) :
    ((⨂[K] _ : I, Dual K V) ⊗[K] W) →ₗ[K] ((⨂[K] _ : I, Dual K V) ⊗[K] W) :=
  TensorProduct.map (PiTensorProduct.map
    (fun j => (Function.update (fun _ : I => LinearMap.id) i T j).dualMap)) LinearMap.id

theorem contract_pullSlot [DecidableEq I] (i : I) (T : V →ₗ[K] V)
    (t : (⨂[K] _ : I, Dual K V) ⊗[K] W) (v : I → V) :
    contract (pullSlot i T t) v = contract t (Function.update v i (T (v i))) := by
  unfold pullSlot
  rw [contract_map, LinearMap.id_apply]
  congr 1
  funext j
  by_cases h : j = i <;> simp [h]

/-- Lie action on the mixed tensor. On a covector f the action of T is
minus f composed with T. -/
def lieAction (I J : Type*) [Fintype I] [DecidableEq I] (T : V →ₗ[K] V) :
    MixedTensor K V I J →ₗ[K] MixedTensor K V I J :=
  TensorProduct.map (LinearMap.id : (⨂[K] _ : I, Dual K V) →ₗ[K] _)
      (symmetricDerivation (T.compLeft J)).toLinearMap +
    (-1 : K) • ∑ i : I, pullSlot (W := SymmetricAlgebra K (J → V)) i T

theorem contract_lieAction [DecidableEq I] (T : V →ₗ[K] V)
    (t : MixedTensor K V I J) (v : I → V) :
    contract (lieAction I J T t) v =
      symmetricDerivation (T.compLeft J) (contract t v) -
        ∑ i, contract t (Function.update v i (T (v i))) := by
  have hid : (LinearMap.id : (⨂[K] _ : I, Dual K V) →ₗ[K] _) =
      PiTensorProduct.map (fun _ : I => (LinearMap.id : V →ₗ[K] V).dualMap) := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro f
    rw [LinearMap.compMultilinearMap_apply, LinearMap.compMultilinearMap_apply,
      LinearMap.id_apply, PiTensorProduct.map_tprod]
    rfl
  unfold lieAction
  rw [LinearMap.add_apply, hid, map_add, add_apply, contract_map,
    LinearMap.smul_apply, LinearMap.sum_apply, map_smul, smul_apply, map_sum,
    sum_apply, neg_one_smul, ← sub_eq_add_neg]
  simp only [contract_pullSlot, LinearMap.id_apply]
  rfl

variable [Fintype J] [CharZero K] {a : ℕ} {c : K}

/-- No positive determinant eigenvector in the mixed tensor representation. -/
theorem no_positive_det_gl
    (hd : Fintype.card J < finrank K V) (ha : 0 < a)
    (t : MixedTensor K V I J)
    (h : ∀ g : V ≃ₗ[K] V, glAction I J g t = (LinearMap.det g.toLinearMap) ^ a • t) :
    t = 0 := by
  apply contract.map_eq_zero_iff.mp
  apply symmetric_zero_of_gl_covariance hd ha
  intro g v
  have he := contract_glAction g t v
  rw [h, map_smul, smul_apply] at he
  exact he

/-- Lie characters c times trace, including every positive real c. -/
theorem no_det_lie [DecidableEq I]
    (hd : Fintype.card J < finrank K V) (hc : ∀ n : ℕ, c + n ≠ 0)
    (t : MixedTensor K V I J)
    (h : ∀ T : V →ₗ[K] V, lieAction I J T t = (c * LinearMap.trace K V T) • t) :
    t = 0 := by
  apply contract.map_eq_zero_iff.mp
  apply symmetric_zero_of_lie_covariance hd hc
  intro T v
  have he := contract_lieAction T t v
  rw [h, map_smul, smul_apply] at he
  exact eq_sub_iff_add_eq.mp he

theorem no_positive_det_lie [DecidableEq I] [LinearOrder K] [IsStrictOrderedRing K]
    (hd : Fintype.card J < finrank K V) (hc : 0 < c)
    (t : MixedTensor K V I J)
    (h : ∀ T : V →ₗ[K] V, lieAction I J T t = (c * LinearMap.trace K V T) • t) :
    t = 0 :=
  no_det_lie hd (shifts_ne_zero_of_pos hc) t h

end HaefligerThurston.Determinant
