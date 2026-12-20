import HigherRealTuples

/-! Independent tensor slots, projection to supported exterior powers
and the diagonal action on their elementary vectors. -/

noncomputable section
namespace HaefligerThurston.Pinned.External
open Module Universal Pack ExteriorAlgebra
open scoped TensorProduct

variable {R A L : Type} [Fintype R] [DecidableEq R] [AddCommGroup A] [Module ℚ A]
    [LieRing L] [LieAlgebra ℚ L] (W : Single R A) (q : ℕ)

abbrev Slots (q : ℕ) := Option (Fin q)
abbrev Fiber := (copies W (Fin q)).Fiber

def ordered : MultilinearMap ℚ (fun _ : Fin (q+1) => R → A) (Fiber W q) :=
  MultilinearMap.domDomCongr (finSuccEquiv q).symm (tuple W (Fin q))

omit [Fintype R] in
lemma ordered_apply (x : Fin (q+1) → R → A) :
    ordered W q x = tuple W (Fin q) (x ∘ (finSuccEquiv q).symm) := rfl

lemma ordered_action (f : Positive R ℚ) (x : Fin (q+1) → R → A) :
    ⁅f,ordered W q x⁆ =
      ∑ j, ordered W q (Function.update x j (fieldAction W f (x j))) := by
  rw [ordered_apply,tuple_action]
  symm
  refine Fintype.sum_equiv (finSuccEquiv q) _ _ fun j => ?_
  rw [ordered_apply,Function.comp_apply,Equiv.symm_apply_apply]
  have e := Function.update_comp_eq_of_injective x (finSuccEquiv q).symm.injective
    (finSuccEquiv q j) (fieldAction W f (x j))
  rw [Equiv.symm_apply_apply] at e
  rw [e]

variable (put : (R → A) →ₗ[ℚ] L)

def wedgeSlots : MultilinearMap ℚ (fun _ : Slots q => L) (CE.E ℚ L) :=
  MultilinearMap.domDomCongr (finSuccEquiv q) (ιMulti ℚ (q+1)).toMultilinearMap

def lowerOne (κ : Direction R (Fin q)) : Tensor (Slots q) A →ₗ[ℚ] CE.E ℚ L :=
  PiTensorProduct.lift ((wedgeSlots (L:=L) q).compLinearMap fun j =>
    put.comp (LinearMap.single ℚ (fun _ : R => A) (κ j)))

def lower : Fiber W q →ₗ[ℚ] CE.E ℚ L :=
  ∑ κ, (lowerOne q put κ).comp
    ((LinearMap.proj κ).comp (copies W (Fin q)).unpack.toLinearMap)

lemma lower_apply (v : Fiber W q) :
    lower W q put v = ∑ κ, lowerOne q put κ ((copies W (Fin q)).unpack v κ) := by
  simp only [lower,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.proj_apply,
    LinearEquiv.coe_coe]

omit [Fintype R] in
lemma lower_one (κ : Direction R (Fin q)) (v : Slots q → A) :
    lowerOne q put κ (PiTensorProduct.tprod ℚ v) =
      ιMulti ℚ (q+1) (fun j => put (Pi.single (κ (finSuccEquiv q j)) (v (finSuccEquiv q j)))) := by
  rw [lowerOne,PiTensorProduct.lift.tprod]
  rfl

lemma lower_tuple (x : Slots q → R → A) :
    lower W q put (tuple W (Fin q) x) =
      ιMulti ℚ (q+1) (fun j => put (x (finSuccEquiv q j))) := by
  rw [lower_apply]
  simp only [tuple_apply,lowerOne,PiTensorProduct.lift.tprod,
    MultilinearMap.compLinearMap_apply,LinearMap.comp_apply,LinearMap.single_apply,args]
  have h := (wedgeSlots (L:=L) q).map_sum (fun (j : Slots q) (a : R) => put (Pi.single a (x j a)))
  rw [←h]
  have he (j : Slots q) : (∑ a, put (Pi.single a (x j a))) = put (x j) := by
    rw [←map_sum]
    congr 1
    funext t
    rw [Finset.sum_apply,Fintype.sum_pi_single]
  simp only [he]
  rfl

lemma lower_ordered (x : Fin (q+1) → R → A) :
    lower W q put (ordered W q x) = ιMulti ℚ (q+1) (put ∘ x) := by
  rw [ordered_apply,lower_tuple]
  simp only [Function.comp_apply,Equiv.symm_apply_apply]
  rfl

lemma ordered_induction {P : Fiber W q → Prop}
    (pure : ∀ x, P (ordered W q x))
    (add : ∀ u v, P u → P v → P (u+v)) (smul : ∀ c : ℚ, ∀ v, P v → P (c • v))
    (v : Fiber W q) : P v := by
  refine tuple_induction W ?_ add smul v
  intro x
  have h := pure (x ∘ finSuccEquiv q)
  rw [ordered_apply] at h
  simpa [Function.comp_assoc] using h

end HaefligerThurston.Pinned.External
