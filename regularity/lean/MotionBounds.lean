import CollarInverse
import SlitGlobal
import ThinScaleStrip
import FourierGaugeExtension

/-! Uniform families in all fixed derivative orders. For the isotopy
of a perturbation the first-derivative test is independent of displacement. -/
noncomputable section
namespace HaefligerThurston.Motion
open Rapid Filter Real Set Metric ThinArray ThinArray.Internal
open scoped ContDiff RealInnerProductSpace
variable {I E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : I → E → F} {u : I → E → E} {a : Weight I} {n : ℕ} {b c : ℝ}


structure Bounded (f : I → E → F) : Prop where
  smooth : ∀ i, ContDiff ℝ ∞ (f i)
  estimate : ∀ n, ∃ c, 0≤c ∧ ∀ i, Size (f i) n c

namespace Bounded
variable (h : Bounded f)
include h

lemma value : ∃ C : ℝ, 0≤C ∧ ∀ i x, ‖f i x‖≤C := by
  obtain ⟨C,a,u⟩ := h.estimate 0
  exact ⟨_,a,fun i x => (u i x).value⟩

lemma jets (a : Weight I) (U : I → Set E) : Jets a.val U f := by
  refine ⟨h.smooth,?_⟩
  intro n
  obtain ⟨c,b,e⟩ := h.estimate (n+1)
  exact ⟨_,Moderate.const _ b,fun i x _ k hk => e i x (k+1) (Nat.succ_le_succ hk)⟩

lemma post {L : I → F →L[ℝ] G} (hb : 0≤b) (e : ∀ i, ‖L i‖≤b) :
    Bounded (fun i => L i ∘ f i) := by
  refine ⟨fun i => (L i).contDiff.comp (h.smooth i),?_⟩
  intro n
  obtain ⟨c,a,w⟩ := h.estimate n
  refine ⟨b*c,mul_nonneg hb a,?_⟩
  intro i x j hj
  exact ((L i).norm_iteratedFDeriv_comp_left (h.smooth i).contDiffAt (by simp)).trans
    (mul_le_mul (e i) (w i x j hj) (norm_nonneg _) hb)

lemma pre {L : I → G →L[ℝ] E} (hb : 1≤b) (e : ∀ i, ‖L i‖≤b) :
    Bounded (fun i => f i ∘ L i) := by
  refine ⟨fun i => (h.smooth i).comp (L i).contDiff,?_⟩
  intro n
  obtain ⟨c,a,w⟩ := h.estimate n
  have tb := zero_le_one.trans hb
  refine ⟨c*b^n,by positivity,?_⟩
  intro i x j hj
  rw [(L i).iteratedFDeriv_comp_right (h.smooth i) x (by simp)]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact mul_le_mul (w i _ j hj)
    ((pow_le_pow_left₀ (norm_nonneg _) (e i) j).trans (pow_le_pow_right₀ hb hj)) (by positivity) a

end Bounded
end HaefligerThurston.Motion
