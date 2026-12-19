import ShiftDimension

/-! If a multiplicative property holds for all sufficiently small
maps, then it holds at the endpoint of every smooth compactly
supported isotopy. The only topology used is on Euclidean parameters. -/
noncomputable section
namespace HaefligerThurston.Nearby
open Rapid Shifts Filter Metric Set Topology
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma first_cont {f : ℝ → E → E}
    (h : ContDiff ℝ ∞ (fun p : ℝ × E => f p.1 p.2)) :
    Continuous (fun p : ℝ × E => fderiv ℝ (f p.1) p.2) := by
  let F : ℝ × E → E := fun p => f p.1 p.2
  have e : (fun p : ℝ × E => fderiv ℝ (f p.1) p.2) =
      (fun p => (fderiv ℝ F p).comp (ContinuousLinearMap.inr ℝ ℝ E)) := by
    funext p
    have a := (h.differentiable (by simp) p).hasFDerivAt
    exact (a.comp (f:=fun y => (p.1,y)) p.2 (hasFDerivAt_prodMk_right (𝕜:=ℝ) p.1 p.2)).fderiv
  rw [e]
  exact (h.fderiv_right (m:=∞) (by simp)).continuous.clm_comp continuous_const

variable [ProperSpace E]

lemma small_family (p : ℝ → Diff E) {r t ε : ℝ}
    (h : ContDiff ℝ ∞ (fun y : ℝ × E => p y.1 • y.2))
    (hs : ∀ s, Inside (p s).val r) (he : p t = 1) (hp : 0 < ε) :
    ∀ᶠ s in 𝓝 t, Rapid.gauge (p s) 1 ≤ ε := by
  have d : ContDiff ℝ ∞ (fun y : ℝ × E => move (p y.1) y.2) := h.sub contDiff_snd
  have u : ∀ᶠ s in 𝓝 t, ∀ x ∈ closedBall (0:E) r,
      ‖move (p s) x‖ < ε ∧ ‖fderiv ℝ (move (p s)) x‖ < ε := by
    apply (isCompact_closedBall _ _).eventually_forall_of_forall_eventually
    intro x _
    have v := (d.continuous.norm.continuousAt (x:=(t,x)))
    have q := ((first_cont (f:=fun s => move (p s)) d).norm.continuousAt (x:=(t,x)))
    have a : ‖move (p t) x‖ < ε := by rw [he];exact ((Size.one 1 x).value.trans_lt hp)
    have b : ‖fderiv ℝ (move (p t)) x‖ < ε := by
      rw [he,←norm_iteratedFDeriv_one];exact (Size.one 1 x _ le_rfl).trans_lt hp
    exact (v.eventually (gt_mem_nhds a)).and (q.eventually (gt_mem_nhds b))
  filter_upwards [u] with s hv
  apply gauge_le
  intro x
  by_cases hx : x ∈ closedBall (0:E) r
  · intro i hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · rw [norm_iteratedFDeriv_zero];exact (hv _ hx).1.le
    · rw [norm_iteratedFDeriv_one];exact (hv _ hx).2.le
  · exact (Fixes.off (n:=1) isClosed_closedBall (Inside.fixes (u:=p s) (hs s)) hx).mono le_rfl hp.le

end HaefligerThurston.Nearby
