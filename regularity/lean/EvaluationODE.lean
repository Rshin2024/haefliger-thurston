import EvaluationImplicit
/-!
# Smooth global flow of a compactly supported autonomous vector field
-/
noncomputable section
namespace HaefligerThurston.Evaluation
open Smooth
open scoped ContDiff NNReal

/-- Smooth global solutions on an arbitrary real Banach space for smooth
compactly supported fields. Joint smoothness, not just smooth trajectories. -/
theorem smooth_global {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : E → E} (hf : ContDiff ℝ ∞ F) (hc : HasCompactSupport F) :
    ∃ G : Global.System F, ContDiff ℝ ∞ (Function.uncurry G.map) := by
  obtain ⟨K,hk⟩ := Path.lipschitz hf hc
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hf.continuous
  have hl : ∀ x, ‖F x‖ ≤ (C.toNNReal:ℝ) :=
    fun x => (hC x).trans (Real.le_coe_toNNReal _)
  obtain ⟨G⟩ := Global.system hk hl
  exact ⟨G,G.smooth hk (Path.regular_at_zero hf hc hl G)⟩

theorem existence (ι : Type) [Fintype ι] [DecidableEq ι] : Existence ι := by
  intro z X hx
  let F := fun x => (-z) • vector X x
  have hf : ContDiff ℝ ∞ F := (contDiff_const (c:= -z)).smul (vector_smooth X)
  have hc : HasCompactSupport F := by
    apply HasCompactSupport.intro (isCompact_closedBall 0 2)
    intro x h
    have he := lt_of_not_ge (mt Metric.mem_closedBall.mpr h)
    simp [F,vector_zero hx he]
  obtain ⟨G,hG⟩ := smooth_global hf hc
  exact ⟨G.map,hG,G.initial,G.velocity⟩

end HaefligerThurston.Evaluation
