import Gap.WHilbertOuter
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-! Extend the estimate for continuous compactly supported inputs to all of L²
before restricting to the common orthogonal complement of the finite tests. -/
noncomputable section
namespace Gap.W
open MeasureTheory Critical.Spectral
open scoped Topology InnerProductSpace

variable {n : ℕ}

/-- The representatives can have arbitrary compact support in the whole chart. -/
theorem dense_cont_compact (n : ℕ) :
    Dense {z : Hn n | ∃ f : E n → ℝ, Continuous f ∧ HasCompactSupport f ∧
      (z : E n → ℝ) =ᵐ[volume] f} := by
  intro z
  refine (mem_closure_iff_nhds_basis Metric.nhds_basis_closedEBall).2 fun ε hε => ?_
  obtain ⟨f,hf,he,hc,hm⟩ :=
    (Lp.memLp z).exists_hasCompactSupport_eLpNorm_sub_le (by norm_num) hε.ne'
  refine ⟨hm.toLp f, ⟨f,hc,hf,hm.coeFn_toLp⟩, ?_⟩
  rwa [Metric.mem_closedEBall', ← Lp.toLp_coeFn z (Lp.memLp z), Lp.edist_toLp_toLp]

theorem restricted_of_cont (P : Hn n →L[ℝ] Hn n) {b : ℝ} (hb : 0 < b)
    {J : Type} [Fintype J] (u : J → Hn n)
    (h : ∀ z : Hn n, ∀ f : E n → ℝ, Continuous f → HasCompactSupport f →
      (z : E n → ℝ) =ᵐ[volume] f →
      ‖P z‖ ^ 2 ≤ b^2 * ‖z‖^2 + ∑ j, inner ℝ z (u j) ^ 2) :
    RestrictedGap P b := by
  have hl : Continuous (fun z : Hn n => ‖P z‖^2) := P.continuous.norm.pow 2
  have hr : Continuous (fun z : Hn n => b^2 * ‖z‖^2 + ∑ j, inner ℝ z (u j)^2) := by
    refine (continuous_const.mul (continuous_id.norm.pow 2)).add ?_
    exact continuous_finsetSum _ fun j _ => (continuous_id.inner (continuous_const (y := u j))).pow 2
  have ha (z : Hn n) : ‖P z‖^2 ≤ b^2 * ‖z‖^2 + ∑ j, inner ℝ z (u j)^2 := by
    refine closure_minimal ?_ (isClosed_le hl hr) (dense_cont_compact n z)
    rintro y ⟨f,hc,hf,he⟩
    exact h y f hc hf he
  let V := Submodule.span ℝ (Set.range u)
  refine ⟨V, FiniteDimensional.span_of_finite ℝ (Set.finite_range u), ?_⟩
  intro z hz
  have ho (j : J) : inner ℝ z (u j) = 0 :=
    (V.mem_orthogonal' z).mp hz _ (Submodule.subset_span (Set.mem_range_self j))
  apply le_of_sq_le_sq _ (mul_nonneg hb.le (norm_nonneg _))
  rw [mul_pow]
  simpa only [ho, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero, add_zero] using ha z

end Gap.W
