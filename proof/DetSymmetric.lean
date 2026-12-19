import Det
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.Derivation.Basic

/-!
# The determinant obstruction in the symmetric algebra

We work with the symmetric algebra itself. We prove that evaluations separate
its elements and construct the induced derivation by a square-zero extension.
The only hypotheses on a candidate intertwiner are the dimension and exponent
inequalities and the ordinary group or Lie algebra intertwining equation.
-/

noncomputable section

namespace HaefligerThurston.Determinant
open Module SymmetricAlgebra

variable {K M V I J : Type*} [Field K] [AddCommGroup M] [Module K M]
  [AddCommGroup V] [Module K V]

/-- An infinite base field suffices for evaluation to detect every
nonzero element of a symmetric algebra. -/
theorem symmetric_zero_of_evaluations [Infinite K] (p : SymmetricAlgebra K M)
    (h : ∀ e : SymmetricAlgebra K M →ₐ[K] K, e p = 0) :
    p = 0 := by
  let E := equivMvPolynomial (Free.chooseBasis K M)
  apply E.injective
  rw [map_zero]
  apply MvPolynomial.funext
  intro y
  rw [map_zero, ← MvPolynomial.aeval_eq_eval]
  exact h ((MvPolynomial.aeval y).comp E.toAlgHom)

/-- Substitution on generators of the symmetric algebra. -/
def symmetricMap (T : M →ₗ[K] M) :
    SymmetricAlgebra K M →ₐ[K] SymmetricAlgebra K M :=
  lift ((ι K M).comp T)

@[simp] theorem symmetricMap_generator (T : M →ₗ[K] M) (u : M) :
    symmetricMap T (ι K M u) = ι K M (T u) := by
  simp [symmetricMap]

/-- Substitution by the identity plus ε T, where ε² = 0. -/
private def firstOrderMap (T : M →ₗ[K] M) :
    SymmetricAlgebra K M →ₐ[K] TrivSqZeroExt (SymmetricAlgebra K M) (SymmetricAlgebra K M) :=
  let A := SymmetricAlgebra K M
  let i₀ := (TrivSqZeroExt.inlAlgHom K A A).toLinearMap
  let i₁ := (TrivSqZeroExt.inrHom A A).restrictScalars K
  lift (i₀.comp (ι K M) + i₁.comp ((ι K M).comp T))

private theorem firstOrderMap_generator (T : M →ₗ[K] M) (u : M) :
    firstOrderMap T (ι K M u) = TrivSqZeroExt.inl (ι K M u) +
      TrivSqZeroExt.inr (ι K M (T u)) := by
  unfold firstOrderMap
  rw [SymmetricAlgebra.lift_ι_apply]
  rfl

private theorem firstOrderMap_fst (T : M →ₗ[K] M) (p : SymmetricAlgebra K M) :
    (firstOrderMap T p).fst = p := by
  let A := SymmetricAlgebra K M
  have h : (TrivSqZeroExt.fstHom K A A).comp (firstOrderMap T) = AlgHom.id K A := by
    apply SymmetricAlgebra.algHom_ext
    apply LinearMap.ext
    intro u
    change (firstOrderMap T (ι K M u)).fst = ι K M u
    simp [firstOrderMap_generator]
  exact DFunLike.congr_fun h p

/-- The induced derivation on the symmetric algebra. -/
def symmetricDerivation (T : M →ₗ[K] M) :
    Derivation K (SymmetricAlgebra K M) (SymmetricAlgebra K M) :=
  let A := SymmetricAlgebra K M
  let π := (TrivSqZeroExt.sndHom A A).restrictScalars K
  Derivation.mk' (π.comp (firstOrderMap T).toLinearMap) (by
    intro p q
    change (firstOrderMap T (p * q)).snd = p • (firstOrderMap T q).snd +
      q • (firstOrderMap T p).snd
    rw [map_mul, TrivSqZeroExt.snd_mul, firstOrderMap_fst, firstOrderMap_fst,
      IsCentralScalar.op_smul_eq_smul])

@[simp] theorem symmetricDerivation_generator (T : M →ₗ[K] M) (u : M) :
    symmetricDerivation T (ι K M u) = ι K M (T u) := by
  change (firstOrderMap T (ι K M u)).snd = _
  simp [firstOrderMap_generator]

/-- The action is fixed at a point exactly as needed for the GL argument. -/
theorem evaluation_symmetricMap (T : M →ₗ[K] M)
    (e : SymmetricAlgebra K M →ₐ[K] K) (h : ∀ u, e (ι K M (T u)) = e (ι K M u))
    (p : SymmetricAlgebra K M) :
    e (symmetricMap T p) = e p := by
  have he : e.comp (symmetricMap T) = e := by
    apply SymmetricAlgebra.algHom_ext
    apply LinearMap.ext
    intro u
    change e (symmetricMap T (ι K M u)) = e (ι K M u)
    rw [symmetricMap_generator, h]
  exact DFunLike.congr_fun he p

/-- When an evaluation kills T on generators, Leibniz gives vanishing on
the whole symmetric algebra. -/
theorem evaluation_symmetricDerivation (T : M →ₗ[K] M)
    (e : SymmetricAlgebra K M →ₐ[K] K) (h : ∀ u, e (ι K M (T u)) = 0)
    (p : SymmetricAlgebra K M) :
    e (symmetricDerivation T p) = 0 := by
  induction p using SymmetricAlgebra.induction with
  | algebraMap r => rw [Derivation.map_algebraMap, map_zero]
  | ι u => rw [symmetricDerivation_generator, h]
  | add p q hp hq => simp [hp, hq]
  | mul p q hp hq => simp [smul_eq_mul, hp, hq]

variable [Fintype J]

/-- Restrict an algebra evaluation to the generators in each column. -/
theorem evaluation_columns (e : SymmetricAlgebra K (J → V) →ₐ[K] K) :
    ∃ x : J → Dual K V, ∀ u : J → V, e (ι K (J → V) u) = ∑ j, x j (u j) := by
  classical
  obtain ⟨x, hx⟩ := (LinearMap.lsum K (fun _ : J => V) K (M := K)).surjective
    (e.toLinearMap.comp (ι K (J → V)))
  refine ⟨x, fun u => ?_⟩
  simpa only [LinearMap.lsum_apply, LinearMap.sum_apply, LinearMap.comp_apply,
    LinearMap.proj_apply, AlgHom.toLinearMap_apply] using (LinearMap.congr_fun hx u).symm

variable [Fintype I] [FiniteDimensional K V] [CharZero K] {a : ℕ}

/-- Group form of the obstruction for the full symmetric algebra. The
action on the direct sum of copies of V is componentwise. -/
theorem symmetric_zero_of_gl_covariance
    (hd : Fintype.card J < finrank K V) (ha : 0 < a)
    (F : MultilinearMap K (fun _ : I => V) (SymmetricAlgebra K (J → V)))
    (h : ∀ (g : V ≃ₗ[K] V) (v : I → V),
      (LinearMap.det g.toLinearMap) ^ a • F (fun i => g (v i)) =
        symmetricMap (g.toLinearMap.compLeft J) (F v)) :
    F = 0 := by
  apply MultilinearMap.ext
  intro v
  apply symmetric_zero_of_evaluations
  intro e
  obtain ⟨x, hx⟩ := evaluation_columns e
  have he : e.toLinearMap.compMultilinearMap F = 0 := by
    apply zero_of_gl_stabilizer hd ha x
    intro g hg w
    change LinearMap.det g.toLinearMap ^ a • e (F (fun i => g (w i))) = e (F w)
    rw [← map_smul, h]
    apply evaluation_symmetricMap
    intro u
    rw [hx, hx]
    apply Finset.sum_congr rfl
    intro j _
    exact LinearMap.congr_fun (hg j) (u j)
  exact congrArg (fun f : MultilinearMap K (fun _ : I => V) K => f v) he

/-- Lie algebra form with the actual derivation on the whole symmetric
algebra. No hypothesis on evaluations or stabilizers is imposed. -/
theorem symmetric_zero_of_lie_covariance [DecidableEq I] {c : K}
    (hd : Fintype.card J < finrank K V) (hc : ∀ n : ℕ, c + n ≠ 0)
    (F : MultilinearMap K (fun _ : I => V) (SymmetricAlgebra K (J → V)))
    (h : ∀ (T : V →ₗ[K] V) (v : I → V),
      (c * LinearMap.trace K V T) • F v +
        ∑ i, F (Function.update v i (T (v i))) =
          symmetricDerivation (T.compLeft J) (F v)) :
    F = 0 := by
  apply MultilinearMap.ext
  intro v
  apply symmetric_zero_of_evaluations
  intro e
  obtain ⟨x, hx⟩ := evaluation_columns e
  have he : e.toLinearMap.compMultilinearMap F = 0 := by
    apply zero_of_lie_stabilizer hd hc x
    intro T hT w
    change (c * LinearMap.trace K V T) • e (F w) +
      ∑ i, e (F (Function.update w i (T (w i)))) = 0
    rw [← map_sum, ← map_smul, ← map_add, h]
    apply evaluation_symmetricDerivation
    intro u
    rw [hx]
    apply Finset.sum_eq_zero
    intro j _
    exact LinearMap.congr_fun (hT j) (u j)
  exact congrArg (fun f : MultilinearMap K (fun _ : I => V) K => f v) he

end HaefligerThurston.Determinant
