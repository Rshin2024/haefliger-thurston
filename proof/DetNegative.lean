import DetTensor
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Negative trace weights without dualizing symmetric powers

Evaluate the mixed tensor on fewer vector arguments than the dimension of V.
Choose a trace-one projection killing all these vectors. The action remaining
on the symmetric algebra has only natural-number weights. This directly
excludes negative characters, even in the whole symmetric algebra.
-/

noncomputable section
namespace HaefligerThurston.Determinant
open Module SymmetricAlgebra

variable {K A M V I J : Type*} [Field K] [CommRing A] [Algebra K A]
  [AddCommGroup M] [Module K M] [AddCommGroup V] [Module K V]

/-- The subspace spanned by eigenvectors of nonnegative integral weights. -/
def naturalWeights (D : Derivation K A A) : Submodule K A :=
  ⨆ n : ℕ, Module.End.eigenspace D.toLinearMap (n : K)

theorem mem_naturalWeights (D : Derivation K A A) (n : ℕ) {p : A}
    (h : D p = (n : K) • p) : p ∈ naturalWeights D :=
  Submodule.mem_iSup_of_mem n (Module.End.mem_eigenspace_iff.mpr h)

/-- Leibniz adds weights on products. -/
theorem naturalWeights_mul {D : Derivation K A A} {p q : A}
    (hp : p ∈ naturalWeights D) (hq : q ∈ naturalWeights D) :
    p * q ∈ naturalWeights D := by
  unfold naturalWeights at hp hq
  refine Submodule.iSup_induction _ (motive := fun x => x * q ∈ naturalWeights D) hp ?_ ?_ ?_
  · intro n x hx
    have hx' : D x = (n : K) • x := Module.End.mem_eigenspace_iff.mp hx
    refine Submodule.iSup_induction _ (motive := fun y => x * y ∈ naturalWeights D) hq ?_ ?_ ?_
    · intro m y hy
      have hy' : D y = (m : K) • y := Module.End.mem_eigenspace_iff.mp hy
      apply mem_naturalWeights D (m + n)
      rw [D.leibniz, hx', hy', smul_eq_mul, smul_eq_mul, mul_smul_comm,
        mul_smul_comm, mul_comm y x, Nat.cast_add, add_smul]
    · rw [mul_zero]
      exact Submodule.zero_mem _
    · intro y z hy hz
      rw [mul_add]
      exact Submodule.add_mem _ hy hz
  · rw [zero_mul]
    exact Submodule.zero_mem _
  · intro x y hx hy
    rw [add_mul]
    exact Submodule.add_mem _ hx hy

theorem naturalWeights_symmetric_projection
    (P : M →ₗ[K] M) (hp : ∀ u, P (P u) = P u) :
    naturalWeights (symmetricDerivation P) = ⊤ := by
  apply Submodule.eq_top_iff'.mpr
  intro p
  induction p using SymmetricAlgebra.induction with
  | algebraMap r =>
    apply mem_naturalWeights _ 0
    simp
  | ι u =>
    have h₁ : ι K M (P u) ∈ naturalWeights (symmetricDerivation P) := by
      apply mem_naturalWeights _ 1
      simp [hp]
    have h₀ : ι K M (u - P u) ∈ naturalWeights (symmetricDerivation P) := by
      apply mem_naturalWeights _ 0
      rw [symmetricDerivation_generator, map_sub P, hp, sub_self, map_zero,
        Nat.cast_zero, zero_smul]
    simpa only [← map_add, add_sub_cancel] using Submodule.add_mem _ h₁ h₀
  | add p q hp hq => exact Submodule.add_mem _ hp hq
  | mul p q hp hq => exact naturalWeights_mul hp hq

/-- Eigenspace independence excludes any other weight. -/
theorem zero_of_non_natural_weight (D : Derivation K A A)
    (hd : naturalWeights D = ⊤) {c : K} (hc : ∀ n : ℕ, c ≠ n)
    {p : A} (hp : D p = c • p) : p = 0 := by
  have htop : (⨆ y ∈ Set.range (Nat.cast : ℕ → K), Module.End.eigenspace D.toLinearMap y) = ⊤ := by
    apply eq_top_iff.mpr
    rw [← hd]
    apply iSup_le
    intro n
    exact le_iSup₂_of_le (n : K) ⟨n, rfl⟩ le_rfl
  have hn : c ∉ Set.range (Nat.cast : ℕ → K) := by
    rintro ⟨n, rfl⟩
    exact hc n rfl
  have he := (Module.End.eigenspaces_iSupIndep D.toLinearMap).disjoint_biSup hn
  rw [htop, disjoint_top] at he
  have hm : p ∈ Module.End.eigenspace D.toLinearMap c :=
    Module.End.mem_eigenspace_iff.mpr hp
  rwa [he, Submodule.mem_bot] at hm

variable [Fintype I] [FiniteDimensional K V]

/-- A proper span of vectors can be annihilated by a rank-one projection. -/
theorem projection_killing_vectors (hd : Fintype.card I < finrank K V) (v : I → V) :
    ∃ P : V →ₗ[K] V, (∀ u, P (P u) = P u) ∧ (∀ i, P (v i) = 0) ∧
      LinearMap.trace K V P = 1 := by
  have hs : Submodule.span K (Set.range v) < ⊤ :=
    lt_top_iff_ne_top.mpr fun h => hd.not_ge (finrank_le_of_span_eq_top h)
  obtain ⟨f, hne, hf⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top hs inferInstance
  obtain ⟨u, hu⟩ := LinearMap.surjective hne 1
  refine ⟨f.smulRight u, ?_, ?_, ?_⟩
  · intro z
    simp [LinearMap.smulRight_apply, hu]
  · intro i
    have hi : f (v i) ∈ (Submodule.span K (Set.range v)).map f :=
      ⟨v i, Submodule.subset_span ⟨i, rfl⟩, rfl⟩
    rw [hf, Submodule.mem_bot] at hi
    simp [LinearMap.smulRight_apply, hi]
  · rw [LinearMap.trace_smulRight, hu]

variable [DecidableEq I] {c : K}

/-- No negative or nonintegral trace weight when there are fewer dual
slots than the dimension. There is no restriction on the polynomial columns. -/
theorem no_non_natural_det_lie (hd : Fintype.card I < finrank K V)
    (hc : ∀ n : ℕ, c ≠ n) (t : MixedTensor K V I J)
    (h : ∀ T : V →ₗ[K] V, lieAction I J T t = (c * LinearMap.trace K V T) • t) :
    t = 0 := by
  apply contract.map_eq_zero_iff.mp
  apply MultilinearMap.ext
  intro v
  obtain ⟨P, hp, hv, ht⟩ := projection_killing_vectors hd v
  have hP (u : J → V) : P.compLeft J (P.compLeft J u) = P.compLeft J u :=
    funext fun j => hp (u j)
  apply zero_of_non_natural_weight _ (naturalWeights_symmetric_projection _ hP) hc
  have he := contract_lieAction P t v
  rw [h, ht, mul_one, map_smul, smul_apply] at he
  simpa only [hv, MultilinearMap.map_update_zero, Finset.sum_const_zero, sub_zero] using he.symm

theorem no_negative_det_lie [LinearOrder K] [IsStrictOrderedRing K]
    (hd : Fintype.card I < finrank K V) (hc : c < 0) (t : MixedTensor K V I J)
    (h : ∀ T : V →ₗ[K] V, lieAction I J T t = (c * LinearMap.trace K V T) • t) :
    t = 0 :=
  no_non_natural_det_lie hd (fun n => (hc.trans_le (Nat.cast_nonneg n)).ne) t h

/-- The moving tensor has no nonzero scalar trace weight of either sign.
There is no order or integrality assumption on the character. -/
theorem no_nonzero_det_lie [CharZero K] [Fintype J]
    (hi : Fintype.card I < finrank K V) (hj : Fintype.card J < finrank K V)
    (hc : c ≠ 0) (t : MixedTensor K V I J)
    (h : ∀ T : V →ₗ[K] V, lieAction I J T t = (c * LinearMap.trace K V T) • t) :
    t = 0 := by
  by_cases hn : ∃ n : ℕ, c = n
  · obtain ⟨n, rfl⟩ := hn
    have hn' : n ≠ 0 := Nat.cast_ne_zero.mp hc
    apply no_det_lie hj _ t h
    intro m
    rw [← Nat.cast_add]
    exact Nat.cast_ne_zero.mpr (by omega)
  · exact no_non_natural_det_lie hi (not_exists.mp hn) t h

end HaefligerThurston.Determinant
