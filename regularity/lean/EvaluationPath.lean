import EvaluationExistence
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Smooth postcomposition on a Banach space of continuous paths

A uniform Taylor estimate follows from the Lipschitz constant of the first
derivative. Iteration works because every derivative still has compact
support. The argument is independent of the choice of compact path domain.
-/
noncomputable section
namespace HaefligerThurston.Evaluation.Path
open Set Metric Filter
open scoped ContDiff Topology NNReal

variable {E F S : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace S] [CompactSpace S]
  {φ : E → F}

def pointwise (P : C(S,E →L[ℝ] F)) (g : C(S,E)) : C(S,F) :=
  ⟨fun s => P s (g s), P.continuous.clm_apply g.continuous⟩

def bundleLinear (S E F : Type) [TopologicalSpace S] [CompactSpace S] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] :
    C(S,E →L[ℝ] F) →ₗ[ℝ] C(S,E) →ₗ[ℝ] C(S,F) :=
  (LinearMap.mk₂ ℝ (M:=C(S,E →L[ℝ] F)) (Nₗ:=C(S,E)) (Pₗ:=C(S,F)) (pointwise (S:=S) (E:=E) (F:=F))
    (by intros;ext; rfl)
    (by intros;ext; rfl)
    (by intro P g h; apply ContinuousMap.ext;intro s;exact map_add (P s) (g s) (h s))
    (by intro t P g; apply ContinuousMap.ext;intro s;exact map_smul (P s) t (g s)))

def bundle (S E F : Type) [TopologicalSpace S] [CompactSpace S] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] :
    C(S,E →L[ℝ] F) →L[ℝ] C(S,E) →L[ℝ] C(S,F) :=
  by
    refine LinearMap.mkContinuous₂ (𝕜:=ℝ) (𝕜₂:=ℝ) (𝕜₃:=ℝ)
      (σ₂₃:=RingHom.id ℝ) (σ₁₃:=RingHom.id ℝ)
      (E:=C(S,E →L[ℝ] F)) (F:=C(S,E)) (G:=C(S,F)) (bundleLinear S E F) 1 ?_
    · intro P g
      rw [one_mul]
      change ‖pointwise P g‖ ≤ ‖P‖ * ‖g‖
      rw [ContinuousMap.norm_le _ (by positivity)]
      intro s
      exact ((P s).le_opNorm _).trans
        (mul_le_mul (P.norm_coe_le_norm s) (g.norm_coe_le_norm s) (norm_nonneg (g s)) (norm_nonneg P))

lemma lipschitz (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) :
    ∃ K : ℝ≥0, LipschitzWith K φ := by
  obtain ⟨C,hC⟩ := (hs.fderiv ℝ).exists_bound_of_continuous (hφ.continuous_fderiv (by simp))
  refine ⟨C.toNNReal,lipschitzWith_of_nnnorm_fderiv_le (hφ.differentiable (by simp)) ?_⟩
  exact fun x => show ‖fderiv ℝ φ x‖ ≤ (C.toNNReal:ℝ) from (hC x).trans (Real.le_coe_toNNReal _)

lemma deviation (hφ : ContDiff ℝ ∞ φ) {K : ℝ≥0} (hk : LipschitzWith K (fderiv ℝ φ)) (u v : E) :
    ‖φ v - φ u - fderiv ℝ φ u (v-u)‖ ≤ K * ‖v-u‖ * ‖v-u‖ := by
  have hv : v ∈ closedBall u ‖v-u‖ := by rw [mem_closedBall,dist_eq_norm]
  apply (convex_closedBall u ‖v-u‖).norm_image_sub_le_of_norm_fderiv_le'
    (fun x _ => hφ.differentiable (by simp) x) _ (mem_closedBall_self (norm_nonneg _)) hv
  intro x hx
  rw [mem_closedBall,dist_eq_norm] at hx
  exact (hk.norm_sub_le x u).trans (mul_le_mul_of_nonneg_left hx K.coe_nonneg)

def post (S : Type) [TopologicalSpace S] (hφ : Continuous φ) : C(S,E) → C(S,F) :=
  ContinuousMap.comp ⟨φ,hφ⟩

lemma derivative (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) (g : C(S,E)) :
    HasFDerivAt (post S hφ.continuous)
      (bundle S E F (post S (hφ.continuous_fderiv (by simp)) g)) g := by
  obtain ⟨K,hK⟩ := lipschitz (hφ.fderiv_right (m:=∞) (by simp)) (hs.fderiv ℝ)
  rw [hasFDerivAt_iff_isLittleO]
  apply Asymptotics.IsLittleO.of_bound
  intro c hc
  have he : ∀ᶠ v : C(S,E) in 𝓝 g, K * ‖v-g‖ < c :=
    (show Continuous (fun v : C(S,E) => K * ‖v-g‖) from by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa using hc))
  filter_upwards [he] with v hv
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro s
  have hl : ‖v s - g s‖ ≤ ‖v-g‖ := (v-g).norm_coe_le_norm s
  exact (deviation hφ hK (g s) (v s)).trans
    (mul_le_mul ((mul_le_mul_of_nonneg_left hl K.coe_nonneg).trans hv.le) hl
      (norm_nonneg _) hc.le)

theorem smooth (S : Type) [TopologicalSpace S] [CompactSpace S]
    (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) :
    ContDiff ℝ ∞ (post S hφ.continuous) := by
  rw [contDiff_infty];intro n
  induction n generalizing F with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact ContinuousMap.continuous_postcomp _
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    refine ⟨fun g => (derivative hφ hs g).differentiableAt, by simp, ?_⟩
    have e : fderiv ℝ (post S hφ.continuous) =
        (bundle S E F) ∘ post S (hφ.continuous_fderiv (by simp)) := by
      funext g; exact (derivative hφ hs g).fderiv
    rw [e]
    exact (bundle S E F).contDiff.comp
      (ih (hφ.fderiv_right (m:=∞) (by simp)) (hs.fderiv ℝ))

end HaefligerThurston.Evaluation.Path
