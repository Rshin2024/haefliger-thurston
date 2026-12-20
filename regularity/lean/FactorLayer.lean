import FactorCutPull

/-!
# One lower-order array in a fragmented expansion

The outer map in the implicit equation is the identity plus a cutoff
times g. Adding the identity does not affect the chain-rule remainder.
Both lower terms are therefore estimated in exactly the same form.
-/

noncomputable section
namespace HaefligerThurston.Factor
open MeasureTheory Set Metric Coordinates Partitions
open scoped ContDiff

namespace Partitions
variable {I : Type*} [Fintype I] [DecidableEq I]
  {T : Space I ≃ₜ Space I} {f u : Space I → Space I} {r : ℕ}

omit [DecidableEq I] in
lemma err_identity (hr : 1 < r) (hf : ContDiff ℝ ∞ f) (ht : ContDiff ℝ ∞ (⇑T))
    (v : Fin r → Space I) (x : Space I) :
    err (id + f) T v x = err f T v x := by
  have he : (id + f) ∘ (⇑T) = ⇑T + f ∘ (⇑T) := rfl
  have hd := ((hasFDerivAt_id (T x)).add
    ((hf.differentiable (by simp) (T x)).hasFDerivAt)).fderiv
  rw [err,err,he,add_top ht (hf.comp ht),add_top contDiff_id hf,id_zero hr,hd,
    add_apply,ContinuousLinearMap.id_apply]
  abel

variable {μ : Measure (Space I)} [μ.IsAddHaarMeasure]
  {B K : Set (Space I)} {M J A H : ℝ}

lemma error_integrable (hB : IsCompact B) (hK : IsCompact K)
    (hr : 3 < r) (hT : Controls μ B K r M J A H f u T) :
    Integrable (fun x => ‖errorArray f T r x‖^2) μ := by
  have hi (t : Fin r → I) : Integrable (fun x => ‖err f T (axes t) x‖^2) μ := by
    apply square_integrable (chain_continuous hT.trans hT.outer (axes t))
    apply HasCompactSupport.intro hK
    intro x hx
    rw [err_sum (by omega : 1 < r) hT.outer hT.trans]
    exact Finset.sum_eq_zero fun c _ => term_support hB.isClosed hT (by omega) c _ x hx
  have he (x : Space I) : ‖errorArray f T r x‖^2 =
      ∑ t : Fin r → I, ‖err f T (axes t) x‖^2 := PiLp.norm_sq_eq_of_L2 _ _
  simp_rw [he]
  exact integrable_finsetSum _ fun t _ => hi t

end Partitions

namespace Coordinates
variable {I : Type*} [Fintype I] [DecidableEq I]
  (μ : Measure (Space I)) [μ.IsAddHaarMeasure]
  {B K : Set (Space I)} {r : ℕ} {M J : ℝ} {ψ : Space I → ℝ}

theorem layer_bound (hs : ContDiff ℝ ∞ ψ) (hk : HasCompactSupport ψ)
    (hB : IsCompact B) (hK : IsCompact K) (hr : 3 < r) (hM : 1 ≤ M) (hJ : 1 ≤ J) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {g u : Space I → Space I} {T : Space I ≃ₜ Space I} {A H : ℝ},
      ContDiff ℝ ∞ g → HasCompactSupport g → total μ (r-1) g ≤ H →
      Controls μ B K r M J A H (ψ • g) u T →
      (∫ x, ‖cutArray ψ g T r x + errorArray (ψ • g) T r x‖^2 ∂μ) ≤ C*H^2 := by
  obtain ⟨C,hc,hcut⟩ := cut_pull μ (M := M) hs hk r (zero_le_one.trans hJ)
  obtain ⟨D,hd,herr⟩ := array_remainder μ hB hK hr hM hJ
  refine ⟨2*(C+D),by positivity,?_⟩
  intro g u T A H hg hkg hh hT
  have h1 := (hcut g hg hkg T hT.trans hT.inverse hT.first hT.jacobian).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (total_nn ..) hh 2) hc)
  have h2 := herr hT
  have hi : Integrable (fun x => ‖cutArray ψ g T r x‖^2) μ := by
    have he (x : Space I) : ‖cutArray ψ g T r x‖^2 =
        ∑ t, ‖cutArray ψ g T r x t‖^2 := PiLp.norm_sq_eq_of_L2 _ _
    simp_rw [he]
    exact integrable_finsetSum _ (fun t _ => cut_integrable μ hs hg hkg hT.trans r t)
  have h3 := binary_sq (μ := μ) (u := fun x => ‖cutArray ψ g T r x‖)
    (v := fun x => ‖errorArray (ψ • g) T r x‖) (a := 1) (b := 1)
    (w := fun x => ‖cutArray ψ g T r x + errorArray (ψ • g) T r x‖)
    (fun _ => norm_nonneg _) hi (error_integrable hB hK hr hT)
    (fun x => by rw [one_mul,one_mul]; exact norm_add_le ..)
  linarith only [h1,h2,h3]

end Coordinates
end HaefligerThurston.Factor
