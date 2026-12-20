import Orbit.Base
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! A uniform estimate for the top derivative of the scalar logarithm.
In the Taylor composition formula, every partition with more than one
block contains a small lower derivative. For the one-block partition the
first derivative of the logarithmic remainder vanishes at the origin. -/

noncomputable section
namespace HTOrbit
open Filter
open scoped ContDiff Topology

private def logRem (z : ℝ) := Real.log (1 + z) - z

private theorem logRem_smooth (d : ℕ) {z : ℝ} (hz : 1 + z ≠ 0) :
    ContDiffAt ℝ d logRem z := by
  have h : ContDiffAt ℝ d (fun w : ℝ => 1 + w) z := contDiffAt_const.add contDiffAt_id
  exact (h.log hz).sub contDiffAt_id

private theorem logRem_first : fderiv ℝ logRem 0 = 0 := by
  have h : HasFDerivAt (fun w : ℝ => 1 + w) (ContinuousLinearMap.id ℝ ℝ) 0 :=
    (hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).const_add (1 : ℝ)
  change fderiv ℝ ((fun w : ℝ => Real.log (1 + w)) - id) 0 = 0
  simpa using ((h.log (by norm_num)).sub (hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ))).fderiv

private def logMajor (d : ℕ) (K : ℝ) (p : ℝ × ℝ) : ℝ :=
  ∑ c : OrderedFinpartition d, ‖iteratedFDeriv ℝ c.length logRem p.1‖ *
    ∏ i : Fin c.length, if c.partSize i < d then p.2 else K

private theorem logMajor_cont (d : ℕ) (K : ℝ) :
    ContinuousAt (logMajor d K) (0, 0) := by
  have h : ContDiffAt ℝ d logRem 0 := logRem_smooth d (by norm_num)
  unfold ContinuousAt logMajor
  apply tendsto_finsetSum
  intro c _
  apply Tendsto.mul
  · have hc := h.continuousAt_iteratedFDeriv (k := c.length) (by exact_mod_cast c.length_le)
    exact (hc.comp (x := ((0, 0) : ℝ × ℝ)) continuous_fst.continuousAt).norm
  · apply tendsto_finsetProd
    intro i _
    by_cases hi : c.partSize i < d
    · simpa only [ContinuousAt, hi, ↓reduceIte] using
        (continuous_snd (X := ℝ) (Y := ℝ)).continuousAt (x := (0, 0))
    · simp only [hi, ↓reduceIte]
      exact tendsto_const_nhds

private theorem logMajor_zero (d : ℕ) [NeZero d] (K : ℝ) :
    logMajor d K (0, 0) = 0 := by
  unfold logMajor
  apply Finset.sum_eq_zero
  intro c _
  by_cases h : ∃ i, c.partSize i < d
  · obtain ⟨i, hi⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), mul_zero]
  · have hs : ∀ i, c.partSize i = d := by
      intro i
      exact le_antisymm (c.partSize_le i) (not_lt.mp fun hi => h ⟨i, hi⟩)
    have hc : c.length * d = d := by
      simpa [Fintype.card_sigma, hs] using Fintype.card_congr c.equivSigma
    have hl : c.length = 1 := Nat.eq_of_mul_eq_mul_right (NeZero.pos d)
      (hc.trans (one_mul d).symm)
    have hz : ‖iteratedFDeriv ℝ c.length logRem 0‖ = 0 := by
      rw [hl, norm_iteratedFDeriv_one, logRem_first, norm_zero]
    exact mul_eq_zero_of_left hz _

private theorem logMajor_bound {d : Shape} {K τ : ℝ} (u : E d → ℝ) (x : E d)
    (hu : ContDiff ℝ d.d u) (hx : 1 + u x ≠ 0)
    (hl : ∀ j : ℕ, j < d.d → ‖iteratedFDeriv ℝ j u x‖ ≤ τ)
    (ht : ‖iteratedFDeriv ℝ d.d u x‖ ≤ K) :
    ‖iteratedFDeriv ℝ d.d (logRem ∘ u) x‖ ≤ logMajor d.d K (u x, τ) := by
  rw [iteratedFDeriv_comp (logRem_smooth d.d hx) (hu.contDiffAt (x := x))
    (show (d.d : ℕ∞ω) ≤ d.d by rfl), FormalMultilinearSeries.taylorComp]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro c _
  refine (c.norm_compAlongOrderedFinpartition_le _ _).trans ?_
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
  intro i _
  change ‖iteratedFDeriv ℝ (c.partSize i) u x‖ ≤ if c.partSize i < d.d then τ else K
  split
  · exact hl _ ‹_›
  · rw [le_antisymm (c.partSize_le i) (not_lt.mp ‹_›)]
    exact ht

theorem scalar_log {d : Shape} (K ε : ℝ) (hK : 0 < K) (hε : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ (u : E d → ℝ) (x : E d), ContDiff ℝ d.d u →
      (∀ j : ℕ, j < d.d → ‖iteratedFDeriv ℝ j u x‖ ≤ τ) →
      ‖iteratedFDeriv ℝ d.d u x‖ ≤ K →
      ‖iteratedFDeriv ℝ d.d (fun y => Real.log |1 + u y|) x -
        iteratedFDeriv ℝ d.d u x‖ ≤ ε := by
  obtain ⟨δ,hδ,hb⟩ := Metric.continuousAt_iff.mp (logMajor_cont d.d K) ε hε
  let τ := min (min (δ/2) (1/2)) K
  have hτ : 0 < τ := by unfold τ; positivity
  have ht : τ < δ := (min_le_of_left_le (min_le_left _ _)).trans_lt (half_lt_self hδ)
  have hs : τ ≤ 1/2 := min_le_of_left_le (min_le_right _ _)
  refine ⟨τ, hτ, ?_⟩
  intro u x hu hl hd
  have hv : |u x| ≤ τ := by
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hl 0 d.hd
  have hx : 1 + u x ≠ 0 := by linarith [(abs_le.mp hv).1]
  have hnear : dist (u x, τ) ((0, 0) : ℝ × ℝ) < δ := by
    simpa only [Prod.dist_eq, Real.dist_eq, sub_zero, abs_of_pos hτ, max_lt_iff]
      using And.intro (hv.trans_lt ht) ht
  have hbound := hb hnear
  rw [logMajor_zero, Real.dist_eq, sub_zero] at hbound
  have hlog : ContDiffAt ℝ d.d (fun y => Real.log |1 + u y|) x := by
    simp only [Real.log_abs]
    exact (contDiffAt_const.add (hu.contDiffAt (x := x))).log hx
  have he : (fun y => Real.log |1 + u y|) - u = logRem ∘ u := by
    funext y
    simp [logRem]
  rw [← iteratedFDeriv_sub_apply hlog hu.contDiffAt, he]
  exact (logMajor_bound u x hu hx hl hd).trans ((le_abs_self _).trans hbound.le)

end HTOrbit

