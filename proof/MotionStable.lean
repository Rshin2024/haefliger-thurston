import MotionParallel
import ThinCompareDirections

/-! Passing rapid scalar bounds through a uniformly controlled family of charts. -/
noncomputable section
namespace HaefligerThurston.Motion
open Rapid Filter Real Set Metric ThinArray ThinArray.Internal
open scoped ContDiff RealInnerProductSpace
variable {I E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : I → E → F} {u : I → E → E} {a : Weight I} {n : ℕ} {b c : ℝ}

namespace Charts
variable (q : Charts I E F) {i : I} {g : Equiv.Perm E}

lemma pull_rapid {v : I → E → G} (q : Charts I E F)
    (h : LocalRapid a.val v) : LocalRapid a.val (fun i => v i ∘ q.enter i) := by
  refine ⟨fun i => (h.smooth i).comp (q.enter i).contDiff,?_⟩
  intro R hR n
  obtain ⟨c,r,u⟩ := h.bounds (q.C*R) (mul_nonneg q.nn hR) n
  refine ⟨_,rate_scale (pow_nonneg q.nn n) r,?_⟩
  intro i x hx j hj
  have he : q.enter i x ∈ closedBall 0 (q.C*R) := mem_closedBall_zero_iff.mpr
    (((q.enter i).le_of_opNorm_le (q.enter_norm i) x).trans
      (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hx) q.nn))
  rw [(q.enter i).iteratedFDeriv_comp_right (h.smooth i) x (by simp)]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,mul_comm _ (c i)]
  exact mul_le_mul (u i _ he j hj)
    ((pow_le_pow_left₀ (norm_nonneg _) (q.enter_norm i) _).trans (pow_le_pow_right₀ q.ample hj))
    (by positivity) (u i _ he).nonneg

lemma unit_positive (a : Weight I) : Internal.Positive a (fun _ => 1) :=
  ⟨fun _ => one_pos,Moderate.one _,by
    change Moderate a.val ((1:I→ℝ)⁻¹)
    rw [inv_one];exact Moderate.one _⟩

open Placement.Linear

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
theorem stable (q : Charts I E F)
    (e : q.parallel u) (r : LocalRapid a.val (fun i => q.normal i ∘ u i)) (v : Bounded u)
    (d : ∀ i x, ‖fderiv ℝ (u i) x‖≤1/8)
    (low : ∀ b : Weight I, Lower b ℝ F (n+1)) :
    ∃ φ : I → Spatial (ℝ × F), Stable a (n+1) φ ∧
      ∀ i z, (φ i).perm (q.frame i z) = q.frame i (z + u i z) := by
  obtain ⟨f,p,h⟩ := q.realization e a v d
  have s : StripMotion a (fun _ => 1) (q.offset u) f :=
    ⟨unit_positive a,q.pull_rapid r,p⟩
  refine ⟨_,s.stable low,fun i z => ?_⟩
  have t := h i (q.frame i z)
  rw [ContinuousLinearEquiv.symm_apply_apply] at t
  rw [s.frame_apply,one_mul,t]

end Charts
end HaefligerThurston.Motion
