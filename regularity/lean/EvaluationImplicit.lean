import EvaluationTrack
import EvaluationPath
/-!
# Smooth dependence at time zero from the Banach implicit function theorem

The unknown path solves u(s)-x-t∫₀ˢ F(u(v))dv=0 on the unit interval.
At t=0 the partial differential in the unknown path is the identity.
Bounded velocity gives continuity of the entire rescaled path at t=0,
so the local implicit solution agrees with the genuine trajectory.
-/
noncomputable section
namespace HaefligerThurston.Evaluation.Path
open Set Filter intervalIntegral
open scoped ContDiff Topology NNReal
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : E → E} {L : ℝ≥0}

def residual (hf : Continuous F) (p : (ℝ × E) × Paths E) :=
  p.2 - constant E p.1.2 - p.1.1 • volterra E (post Interval hf p.2)

lemma residual_smooth (hf : ContDiff ℝ ∞ F) (hc : HasCompactSupport F) :
    ContDiff ℝ ∞ (residual hf.continuous) := by
  have h₁ : ContDiff ℝ ∞ (fun p : (ℝ × E) × Paths E => constant E p.1.2) :=
    (constant E).contDiff.comp (contDiff_snd.comp contDiff_fst)
  have h₂ : ContDiff ℝ ∞ (fun p : (ℝ × E) × Paths E =>
      volterra E (post Interval hf.continuous p.2)) :=
    (volterra E).contDiff.comp ((smooth Interval hf hc).comp contDiff_snd)
  exact (contDiff_snd.sub h₁).sub ((contDiff_fst.comp contDiff_fst).smul h₂)

lemma residual_on_track (hf : Continuous F) (G : Global.System F) (p : ℝ × E) :
    residual hf (p,G.track p) = 0 := by
  apply ContinuousMap.ext; intro s
  change G.track p s - p.2 - p.1 • (∫ u in (0:ℝ)..s.val, F (extend (G.track p) u)) = 0
  rw [G.track_integral hf, sub_self]

lemma partial_invertible (hf : ContDiff ℝ ∞ F) (hc : HasCompactSupport F)
    (x : E) (g : Paths E) :
    ((fderiv ℝ (residual hf.continuous) ((0,x),g)).comp
      (ContinuousLinearMap.inr ℝ (ℝ × E) (Paths E))).IsInvertible := by
  have hd := ((residual_smooth hf hc).differentiable (by simp) ((0,x),g)).hasFDerivAt
  have h := hd.comp (f:=fun v => ((0,x),v)) g (hasFDerivAt_prodMk_right (𝕜:=ℝ) (0,x) g)
  have he : residual hf.continuous ∘ (fun v => ((0,x),v)) = fun v => v - constant E x := by
    funext v; simp [residual]
  rw [he] at h
  exact ⟨ContinuousLinearEquiv.refl ℝ (Paths E),
    ((hasFDerivAt_id g).sub_const (constant E x)).unique h⟩

theorem regular_at_zero (hf : ContDiff ℝ ∞ F) (hc : HasCompactSupport F)
    (hl : ∀ y, ‖F y‖ ≤ L) (G : Global.System F) (x : E) :
    ContDiffAt ℝ ∞ (Function.uncurry G.map) (0,x) := by
  let q : ℝ × E := (0,x)
  let u := (q,G.track q)
  have h : ContDiffAt ℝ ∞ (residual hf.continuous) u := (residual_smooth hf hc).contDiffAt
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hi := partial_invertible hf hc x (G.track q)
  have hg : ContDiffAt ℝ ∞ G.track q := by
    apply (h.contDiffAt_implicitFunction hn hi).congr_of_eventuallyEq
    have ht : Tendsto (fun p => (p,G.track p)) (𝓝 q) (𝓝 u) :=
      (continuousAt_id.prodMk (G.track_cont_zero hl x)).tendsto
    filter_upwards [ht.eventually (h.eventually_apply_eq_iff_implicitFunction hn hi)] with p hp
    exact (hp.mp ((residual_on_track hf.continuous G p).trans
      (residual_on_track hf.continuous G q).symm)).symm
  have he : Function.uncurry G.map = (ContinuousMap.evalCLM ℝ endpoint) ∘ G.track :=
    funext fun p => (G.track_end p).symm
  rw [he]
  exact (ContinuousMap.evalCLM ℝ endpoint).contDiff.contDiffAt.comp _ hg

end HaefligerThurston.Evaluation.Path
