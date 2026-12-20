import FirstOrder.AFitBasic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Normed.Group.Bounded

/-! A global joint extension of the retimed displacement of a single transport.
The parameter cutoff is applied before retiming, so the spatial slices are still
actual displacements of the given transport. -/

noncomputable section
namespace HTFirst.A
open FiniteTransport Filter Metric
open scoped Topology

variable {n k : ℕ}

private def timeCut (k : ℕ) : ContDiffBump (0 : Parameters k × Parameters k) :=
  ⟨2, 3, by norm_num, by norm_num⟩

private lemma simplex_bound (a : Δ k) : ‖a.val‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr ?_
  intro i
  have hi := mem_Icc_of_mem_stdSimplex a.property i
  rw [Real.norm_eq_abs, abs_of_nonneg hi.1]
  exact hi.2

private lemma timeCut_simplex (a b : Δ k) : timeCut k (a.val, b.val) = 1 := by
  apply (timeCut k).one_of_mem_closedBall
  rw [mem_closedBall_zero_iff, Prod.norm_def]
  exact (max_le (simplex_bound a) (simplex_bound b)).trans
    (by change (1:ℝ) ≤ 2; norm_num)

private def src (p : Parameters k × Parameters k) := R k (timeCut k p • p.1)
private def dst (p : Parameters k × Parameters k) := R k (timeCut k p • p.2)

private def extension (x : Row n k) (z : Joint n k) :=
  x.val (src z.1) (dst z.1) z.2 - z.2

private lemma extension_value (x : Row n k) (a b : Δ k) (y : E n) :
    extension x ((a.val, b.val), y) = x.val (rho a) (rho b) y - y := by
  simp only [extension, src, dst, timeCut_simplex, one_smul, rho]

private lemma extension_smooth (x : Row n k) : ContDiff ℝ 1 (extension x) := by
  let F : Joint n k → Parameters k × Parameters k × E n :=
    fun z => ((src z.1).val, (dst z.1).val, z.2)
  have hc : ContDiff ℝ 1 (fun z : Joint n k => timeCut k z.1) :=
    (timeCut k).contDiff.comp contDiff_fst
  have hF : ContDiff ℝ 1 F :=
    ((R_smooth k).comp (hc.smul contDiff_fst.fst)).prodMk
      (((R_smooth k).comp (hc.smul contDiff_fst.snd)).prodMk contDiff_snd)
  refine ContDiff.sub (f := fun z : Joint n k => x.val (src z.1) (dst z.1) z.2) ?_ contDiff_snd
  apply contDiff_iff_contDiffAt.mpr
  intro z
  obtain ⟨V, hV, G, hG, he⟩ := x.property.smooth (src z.1) (dst z.1) z.2
  have hG' : ContDiffOn ℝ 1 G V := hG
  have hV' : V ∈ 𝓝 (F z) := hV
  refine ((hG'.contDiffAt hV').comp z (f := F) hF.contDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [hF.continuous.continuousAt.preimage_mem_nhds hV'] with w hw
  exact (he (src w.1) (dst w.1) w.2 hw).symm

private lemma extension_compact (x : Row n k) : HasCompactSupport (extension x) := by
  obtain ⟨B, hB⟩ := x.property.support
  apply HasCompactSupport.intro
    ((isCompact_closedBall (0 : Parameters k × Parameters k) (timeCut k).rOut).prod
      (isCompact_closedBall (0 : E n) B))
  intro z hz
  by_cases hp : z.1 ∈ closedBall (0 : Parameters k × Parameters k) (timeCut k).rOut
  · have hy : z.2 ∉ closedBall (0 : E n) B := fun h => hz ⟨hp, h⟩
    rw [mem_closedBall_zero_iff, not_le] at hy
    exact sub_eq_zero.mpr (hB _ _ _ hy)
  · have h0 := (timeCut k).zero_of_le_dist (not_le.mp (mt mem_closedBall.mpr hp)).le
    simp only [extension, src, dst, h0, zero_smul, x.property.identity, sub_self]

private lemma extension_spatial (x : Row n k) (ε : ℝ) (hb : Bound x ε)
    (z : Joint n k) (v : E n) :
    ‖fderiv ℝ (extension x) z (0,v)‖ ≤ ε * ‖v‖ := by
  let F : E n → Joint n k := fun y => (z.1, y)
  have hd := ((extension_smooth x).differentiable (by simp) z).hasFDerivAt
  have h := ((hd.comp z.2 (f := F) (hasFDerivAt_prodMk_right (𝕜 := ℝ) z.1 z.2)).add
    (hasFDerivAt_id z.2)).fderiv
  have eq : extension x ∘ F + id = x.val (src z.1) (dst z.1) := by
    funext y
    exact sub_add_cancel _ _
  rw [eq] at h
  have hbound := hb (src z.1) (dst z.1) z.2
  rw [h, add_sub_cancel_right] at hbound
  exact ContinuousLinearMap.le_of_opNorm_le _ hbound v

private theorem extension_bounded (x : Row n k) : ∃ P : ℝ, Extends P x (extension x) := by
  obtain ⟨B, hB⟩ := x.property.support
  have hs := extension_smooth x
  have hc := extension_compact x
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous hs.continuous
  obtain ⟨D, hD⟩ := (hc.fderiv ℝ).exists_bound_of_continuous (hs.continuous_fderiv (by simp))
  let P := max B (max M D)
  have hbp : B ≤ P := le_max_left _ _
  have hmp : M ≤ P := (le_max_left _ _).trans (le_max_right _ _)
  have hdp : D ≤ P := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨P, hs, extension_value x, ?_,
    fun z => (hM z).trans hmp, fun z => (hD z).trans hdp, extension_spatial x⟩
  intro z hz
  exact sub_eq_zero.mpr (hB _ _ _ (hbp.trans_lt hz))

/-- A single bound suffices for the row and all vertex restrictions of no greater degree. -/
theorem fit_exists (x : Row n k) : ∃ P : ℝ, 1 ≤ P ∧ Fit P x := by
  let I := Σ m : Fin (k+1), Fin (m.val+1) → Fin (k+1)
  choose M hM using fun i : I => extension_bounded (FiniteTransport.take i.2 x)
  obtain ⟨P,hP⟩ := Finite.exists_le M
  refine ⟨max 1 P, le_max_left _ _, ?_⟩
  intro m hm u
  let i : I := ⟨⟨m, Nat.lt_succ_of_le hm⟩, u⟩
  exact ⟨_, (hM i).mono ((hP i).trans (le_max_right _ _))⟩

end HTFirst.A
