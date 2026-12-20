import FiniteCritical.AverageFinite
import FiniteCritical.CalculusJacobian
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
Finite norming sets of scalar evaluations of each derivative. Finite-dimensionality
is used to extract a finite cover. No special coordinates are needed.
-/
noncomputable section

namespace Critical.Average

open FiniteOrderTools.Rapid
open MeasureTheory Set
open scoped InnerProductSpace ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n r : ℕ}

/-- A unit evaluation of an n-linear map, followed by a scalar projection. -/
structure Probe (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) where
  d : Fin n → E
  hd : ∀ i, ‖d i‖ ≤ 1
  ℓ : E →L[ℝ] ℝ
  hℓ : ‖ℓ‖ ≤ 1

namespace Probe

def read (P : Probe E n) : (E [×n]→L[ℝ] E) →L[ℝ] ℝ :=
  P.ℓ.comp (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => E) E P.d)

theorem read_le (P : Probe E n) (T : E [×n]→L[ℝ] E) : ‖P.read T‖ ≤ ‖T‖ := by
  have ht : ‖T P.d‖ ≤ ‖T‖ := by
    simpa using T.le_opNorm_mul_prod_of_le (b := fun _ => 1) P.hd
  calc
    _ ≤ ‖P.ℓ‖ * ‖T P.d‖ := P.ℓ.le_opNorm _
    _ ≤ 1 * ‖T‖ := mul_le_mul P.hℓ ht (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

def value (P : Probe E n) (f : E → E) (x : E) : ℝ := P.read (iteratedFDeriv ℝ n f x)

theorem value_le (P : Probe E n) {f : E → E} {a : ℝ} (hf : Size f r a)
    (hn : n ≤ r) (x : E) : ‖P.value f x‖ ≤ a :=
  (P.read_le _).trans (hf x n hn)

theorem continuous (P : Probe E n) {f : E → E} (hf : ContDiff ℝ r f)
    (hn : n ≤ r) : Continuous (P.value f) :=
  P.read.continuous.comp (hf.continuous_iteratedFDeriv (by exact_mod_cast hn))

theorem vanish (P : Probe E n) {f : E → E} {K : Set E} (hK : IsClosed K)
    (hs : ∀ x ∉ K, f x = 0) (x : E) (hx : x ∉ K) : P.value f x = 0 := by
  have ht : tsupport f ⊆ K := closure_minimal
    (fun x hx => by by_contra h; exact hx (hs x h)) hK
  have e : iteratedFDeriv ℝ n f x = 0 := by
    by_contra h
    exact hx (ht (tsupport_iteratedFDeriv_subset (𝕜 := ℝ) n (subset_closure h)))
  rw [value, e, map_zero]

def tail (P : Probe E (n+1)) : Probe E n where
  d := Fin.tail P.d
  hd i := P.hd i.succ
  ℓ := P.ℓ
  hℓ := P.hℓ

theorem value_deriv (P : Probe E (n+1)) {f : E → E} (hf : ContDiff ℝ (n+1 : ℕ) f)
    (x : E) :
    P.value f x = fderiv ℝ (P.tail.value f) x (P.d 0) := by
  have hd : Differentiable ℝ (iteratedFDeriv ℝ n f) :=
    hf.differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self n)
  have he := (P.tail.read.hasFDerivAt.comp x (hd x).hasFDerivAt).fderiv
  change P.ℓ (iteratedFDeriv ℝ (n+1) f x P.d) =
    fderiv ℝ (P.tail.read ∘ iteratedFDeriv ℝ n f) x (P.d 0)
  rw [he, iteratedFDeriv_succ_apply_left]
  rfl

theorem tail_contDiff (P : Probe E (n+1)) {f : E → E} (hf : ContDiff ℝ (n+1 : ℕ) f) :
    ContDiff ℝ 1 (P.tail.value f) := by
  have hd : ContDiff ℝ 1 (iteratedFDeriv ℝ n f) :=
    hf.iteratedFDeriv_right (by rw [Nat.cast_add, Nat.cast_one, add_comm])
  exact P.tail.read.contDiff.comp hd

variable [FiniteDimensional ℝ E]

private theorem finiteTensor (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (n : ℕ) : FiniteDimensional ℝ (E [×n]→L[ℝ] E) := by
  induction n with
  | zero =>
    let L := continuousMultilinearCurryFin0 ℝ E E
    exact FiniteDimensional.of_injective L.toLinearEquiv.toLinearMap L.injective
  | succ n ih =>
    let L := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => E) E
    exact FiniteDimensional.of_injective L.toLinearEquiv.toLinearMap L.injective

omit [FiniteDimensional ℝ E] in
private theorem large_read (T : E [×n]→L[ℝ] E) (h : ‖T‖ = 1) :
    ∃ P : Probe E n, 1/2 < ‖P.read T‖ := by
  have ex : ∃ m : Fin n → E, (1/2 : ℝ) * ∏ i, ‖m i‖ < ‖T m‖ := by
    by_contra! hh
    have hw : ‖T‖ ≤ 1/2 := ContinuousMultilinearMap.opNorm_le_bound (by norm_num) hh
    linarith
  obtain ⟨m, hm⟩ := ex
  have hp : 0 < ∏ i, ‖m i‖ := by
    have ht := T.le_opNorm m
    rw [h, one_mul] at ht
    exact lt_of_le_of_lt (by positivity) (hm.trans_le ht)
  let d := fun i => ‖m i‖⁻¹ • m i
  have hd (i) : ‖d i‖ ≤ 1 := by
    unfold d
    rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ ‖m i‖⁻¹)]
    by_cases e : ‖m i‖ = 0
    · simp [e]
    · rw [inv_mul_cancel₀ e]
  have hT : 1/2 < ‖T d‖ := by
    unfold d
    rw [T.map_smul_univ (fun i => ‖m i‖⁻¹) m, Finset.prod_inv_distrib, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hp.le), lt_inv_mul_iff₀ hp, mul_comm]
    exact hm
  obtain ⟨ℓ, hℓ, e⟩ := exists_dual_vector ℝ (T d) (by linarith)
  refine ⟨⟨d, hd, ℓ, hℓ.le⟩, ?_⟩
  change 1/2 < ‖ℓ (T d)‖
  rw [e]
  simpa using hT

theorem finite_probes (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (n : ℕ) :
    ∃ D : Finset (Probe E n), ∀ T : E [×n]→L[ℝ] E, T ≠ 0 →
      ∃ P ∈ D, ‖T‖ ≤ 2 * ‖P.read T‖ := by
  have := finiteTensor E n
  let := FiniteDimensional.proper ℝ (E [×n]→L[ℝ] E)
  let U := fun P : Probe E n => {T : E [×n]→L[ℝ] E | 1/2 < ‖P.read T‖}
  have hU (P) : IsOpen (U P) := isOpen_lt continuous_const P.read.continuous.norm
  have hc : Metric.sphere (0 : E [×n]→L[ℝ] E) 1 ⊆ ⋃ P, U P := by
    intro T ht
    obtain ⟨P, hp⟩ := large_read T (mem_sphere_zero_iff_norm.mp ht)
    exact Set.mem_iUnion.mpr ⟨P, hp⟩
  obtain ⟨D, hD⟩ := (isCompact_sphere _ _).elim_finite_subcover U hU hc
  refine ⟨D, ?_⟩
  intro T ht
  have hp := norm_pos_iff.mpr ht
  have hw : ‖T‖⁻¹ • T ∈ Metric.sphere (0 : E [×n]→L[ℝ] E) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le),
      inv_mul_cancel₀ hp.ne']
  obtain ⟨P, hP⟩ := Set.mem_iUnion.mp (hD hw)
  obtain ⟨hPD, hP⟩ := Set.mem_iUnion.mp hP
  refine ⟨P, hPD, ?_⟩
  change 1/2 < ‖P.read (‖T‖⁻¹ • T)‖ at hP
  rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le), lt_inv_mul_iff₀ hp] at hP
  linarith

end Probe
end Critical.Average
