import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Operator.Bilinear

/-!
Powering a restricted norm bound and restriction to a chart.
The exceptional subspace need not be invariant under the operator.
-/

noncomputable section
open scoped InnerProductSpace
namespace Critical.Spectral

section Maps
variable {𝕜 E F G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
  [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] [NormedSpace 𝕜 G]

/-- An explicit finite-dimensional enclosure of the image. -/
def HasFiniteRank (K : E →L[𝕜] F) : Prop :=
  ∃ V : Submodule 𝕜 F, FiniteDimensional 𝕜 V ∧ ∀ x, K x ∈ V

theorem HasFiniteRank.finite_range {K : E →L[𝕜] F} (h : HasFiniteRank K) :
    FiniteDimensional 𝕜 (LinearMap.range K.toLinearMap) := by
  obtain ⟨V, hV, hKV⟩ := h
  have hle : LinearMap.range K.toLinearMap ≤ V := by
    rintro _ ⟨x, rfl⟩
    exact hKV x
  exact FiniteDimensional.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

theorem hasFiniteRank_iff (K : E →L[𝕜] F) :
    HasFiniteRank K ↔ FiniteDimensional 𝕜 (LinearMap.range K.toLinearMap) :=
  ⟨HasFiniteRank.finite_range, fun h => ⟨_, h, fun x => ⟨x, rfl⟩⟩⟩

theorem HasFiniteRank.zero : HasFiniteRank (0 : E →L[𝕜] F) :=
  ⟨⊥, inferInstance, fun _ => Submodule.zero_mem _⟩

theorem HasFiniteRank.add {K L : E →L[𝕜] F} (hK : HasFiniteRank K) (hL : HasFiniteRank L) :
    HasFiniteRank (K + L) := by
  obtain ⟨U, hU, hu⟩ := hK
  obtain ⟨V, hV, hv⟩ := hL
  exact ⟨U ⊔ V, inferInstance, fun x =>
    Submodule.mem_sup.mpr ⟨_, hu x, _, hv x, rfl⟩⟩

theorem HasFiniteRank.post {K : E →L[𝕜] F} (hK : HasFiniteRank K) (A : F →L[𝕜] G) :
    HasFiniteRank (A.comp K) := by
  obtain ⟨V, hV, hv⟩ := hK
  exact ⟨V.map A.toLinearMap, Module.Finite.map V A.toLinearMap, fun x => ⟨_, hv x, rfl⟩⟩

theorem HasFiniteRank.pre {K : E →L[𝕜] F} (hK : HasFiniteRank K) (B : G →L[𝕜] E) :
    HasFiniteRank (K.comp B) := by
  obtain ⟨V, hV, hv⟩ := hK
  exact ⟨V, hV, fun x => hv (B x)⟩

/-- Noncommuting powers agree modulo the finite-rank ideal. -/
theorem HasFiniteRank.pow_sub_pow {P R : E →L[𝕜] E} (h : HasFiniteRank (P - R)) (m : ℕ) :
    HasFiniteRank (P ^ m - R ^ m) := by
  induction m with
  | zero =>
    rw [pow_zero, pow_zero, sub_self]
    exact HasFiniteRank.zero
  | succ m ih =>
    have he : P ^ (m+1) - R ^ (m+1) =
        P.comp (P ^ m - R ^ m) + (P - R).comp (R ^ m) := by
      rw [pow_succ', pow_succ']
      change P * P ^ m - R * R ^ m = P * (P ^ m - R ^ m) + (P - R) * R ^ m
      rw [mul_sub, sub_mul, sub_add_sub_cancel]
    rw [he]
    exact (ih.post P).add (h.pre _)

/-- Compression between contractions, e.g. zero extension and chart restriction. -/
theorem compress {P R K : E →L[𝕜] E} (h : P = R + K) (hk : HasFiniteRank K)
    {b : ℝ} (hr : ‖R‖ ≤ b)
    (A : E →L[𝕜] F) (B : F →L[𝕜] E) (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1) :
    A.comp (P.comp B) = A.comp (R.comp B) + A.comp (K.comp B) ∧
    ‖A.comp (R.comp B)‖ ≤ b ∧ HasFiniteRank (A.comp (K.comp B)) := by
  refine ⟨?_, ?_, (hk.pre B).post A⟩
  · rw [h]
    ext x
    simp
  · calc
      ‖A.comp (R.comp B)‖ ≤ ‖A‖ * ‖R.comp B‖ := A.opNorm_comp_le _
      _ ≤ 1 * ‖R.comp B‖ := mul_le_mul_of_nonneg_right ha (norm_nonneg _)
      _ = ‖R.comp B‖ := one_mul _
      _ ≤ ‖R‖ * ‖B‖ := R.opNorm_comp_le _
      _ ≤ ‖R‖ * 1 := mul_le_mul_of_nonneg_left hb (norm_nonneg _)
      _ ≤ b := by simpa using hr
end Maps

section Hilbert
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- The exceptional subspace and the bound on its orthogonal complement. -/
def RestrictedGap (P : E →L[𝕜] E) (r : ℝ) : Prop :=
  ∃ V : Submodule 𝕜 E, FiniteDimensional 𝕜 V ∧
    ∀ x ∈ Vᗮ, ‖P x‖ ≤ r * ‖x‖

theorem norm_sub_projection_le (V : Submodule 𝕜 E) [V.HasOrthogonalProjection] (x : E) :
    ‖x - V.starProjection x‖ ≤ ‖x‖ := by
  have h := Submodule.norm_sq_eq_add_norm_sq_starProjection x V
  rw [Submodule.starProjection_orthogonal_val] at h
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [h]
  exact le_add_of_nonneg_left (sq_nonneg _)

/-- Remove the exceptional block using the orthogonal projection on the input. -/
theorem RestrictedGap.split {P : E →L[𝕜] E} {r : ℝ} (h : RestrictedGap P r) (hr : 0 ≤ r) :
    ∃ R : E →L[𝕜] E, ‖R‖ ≤ r ∧ HasFiniteRank (P - R) := by
  obtain ⟨V, hV, hgap⟩ := h
  let R := P.comp (ContinuousLinearMap.id 𝕜 E - V.starProjection)
  refine ⟨R, R.opNorm_le_bound hr ?_, ?_⟩
  · intro x
    exact (hgap _ (Submodule.sub_starProjection_mem_orthogonal (K := V) x)).trans
      (mul_le_mul_of_nonneg_left (norm_sub_projection_le V x) hr)
  · have hQ : HasFiniteRank V.starProjection :=
      ⟨V, hV, fun x => (V.orthogonalProjectionOnto x).property⟩
    have he : P - R = P.comp V.starProjection := by
      ext x
      simp [R]
    rw [he]
    exact hQ.post P

/-- Bound powers also on the zero space, without a norm-one assumption. -/
theorem norm_power_le {R : E →L[𝕜] E} {r : ℝ} (hr : 0 ≤ r)
    (hR : ‖R‖ ≤ r) (m : ℕ) : ‖R ^ m‖ ≤ r ^ m := by
  apply ContinuousLinearMap.opNorm_le_bound _ (pow_nonneg hr _)
  intro x
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_assoc]
    exact (R.le_of_opNorm_le hR _).trans (mul_le_mul_of_nonneg_left ih hr)

/-- The finite rank bound for every power, in the form of equation (4). -/
theorem RestrictedGap.power {P : E →L[𝕜] E} {r : ℝ} (h : RestrictedGap P r)
    (hr : 0 ≤ r) (m : ℕ) :
    ∃ R K : E →L[𝕜] E, P ^ m = R + K ∧ ‖R‖ ≤ r ^ m ∧ HasFiniteRank K := by
  obtain ⟨R, hR, hK⟩ := h.split hr
  exact ⟨R ^ m, P ^ m - R ^ m, (add_sub_cancel _ _).symm,
    norm_power_le hr hR m, hK.pow_sub_pow m⟩

/-- A single restricted gap can be amplified to an arbitrarily small remainder. -/
theorem RestrictedGap.amplify {P : E →L[𝕜] E} {r b : ℝ}
    (h : RestrictedGap P r) (hr : 0 ≤ r) (hr1 : r < 1) (hb : 0 < b) :
    ∃ (m : ℕ) (R K : E →L[𝕜] E), P ^ m = R + K ∧ ‖R‖ ≤ b ∧ HasFiniteRank K := by
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hb hr1
  obtain ⟨R, K, he, hR, hK⟩ := h.power hr m
  exact ⟨m, R, K, he, hR.trans hm.le, hK⟩
end Hilbert

end Critical.Spectral
