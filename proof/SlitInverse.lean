import SlitJetInverse

/-!
# Rapidity of the inverse of an unrestricted perturbation
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Slit.Analysis
open Rapid Filter ThinArray.Internal
open scoped ContDiff

variable {I E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a : Weight I} {w : Witness a} {x : I → Equiv.Perm E}
  {n : ℕ} {u v : E → E} {b c : ℝ} {y : E}

lemma positive_bound (h : ContDiff ℝ ∞ v) (hd : At v n y b) {k : ℕ} (hk : 0 < k)
    (le : k ≤ n) : ‖iteratedFDeriv ℝ k (v + id) y‖ ≤ b+1 := by
  rw [iteratedFDeriv_add (h.of_le (by simp)) contDiff_id,Pi.add_apply]
  exact (norm_add_le _ _).trans (add_le_add (hd k le) (id_bound _ hk _))

private lemma absorb {r s k c b : ℝ} (h : r ≤ s + k*(c*b)) (e : s ≤ 1/2*r + c) :
    r ≤ 2*(1+k*b)*c := by linarith

lemma next (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (he : v = -(u ∘ (v+id))) (hf : ∀ z, ‖fderiv ℝ u z‖ ≤ 1/2)
    (hc : Size u (n+1) c) (hb : At v n y b) :
    ‖iteratedFDeriv ℝ (n+1) v y‖ ≤ 2 * (1 + count (n+1)*(b+1)^(n+1)) * c := by
  let z := (v + (id:E → E)) y
  have hg := chain_estimate (n+1) (by omega) hu (hv.add contDiff_id) (x:=y)
    (hc _) (a:=‖fderiv ℝ u z‖) le_rfl (le_add_of_nonneg_left hb.nonneg)
    (fun _ hk hkn => positive_bound hv hb hk (by omega))
  have h₁ : ‖iteratedFDeriv ℝ (n+1) (v+id) y‖ ≤ ‖iteratedFDeriv ℝ (n+1) v y‖ + 1 := by
    rw [iteratedFDeriv_add (hv.of_le (by simp)) contDiff_id,Pi.add_apply]
    exact (norm_add_le _ _).trans (add_le_add le_rfl (id_bound _ (by omega) _))
  have h₂ : ‖fderiv ℝ u z‖ ≤ c := by
    simpa only [norm_iteratedFDeriv_one] using hc z 1 (by omega)
  have e := congrArg (fun v : E → E => ‖iteratedFDeriv ℝ (n+1) v y‖) he
  rw [iteratedFDeriv_neg,Pi.neg_apply,norm_neg] at e
  let r := ‖iteratedFDeriv ℝ (n+1) v y‖
  have h₃ : ‖fderiv ℝ u z‖ * ‖iteratedFDeriv ℝ (n+1) (v+id) y‖ ≤ (1/2)*r + c := by
    apply (mul_le_mul_of_nonneg_left h₁ (norm_nonneg _)).trans
    rw [mul_add,mul_one]
    exact add_le_add (mul_le_mul_of_nonneg_right (hf z) (norm_nonneg _)) h₂
  unfold r at h₃
  exact absorb (e.trans_le hg) h₃

omit [NormedSpace ℝ E] in
lemma inverse_drift (x : I → Equiv.Perm E) (i : I) :
    drift x⁻¹ i = -(drift x i ∘ (drift x⁻¹ i + id)) := by
  rw [drift_plus]
  funext z
  rw [Pi.neg_apply,Function.comp_apply,drift,drift,Pi.inv_apply,show x i ((x i)⁻¹ z) = z from (x i).apply_symm_apply z,neg_sub]

theorem inverse (h : Field w (drift x))
    (hs : ∀ i, ContDiff ℝ ∞ (drift x⁻¹ i))
    (hf : ∀ i z, ‖fderiv ℝ (drift x i) z‖ ≤ 1/2) :
    Field w (drift x⁻¹) := by
  refine ⟨hs,?_⟩
  intro n
  induction n with
  | zero =>
    obtain ⟨b,hb,he⟩ := h.norm 0
    refine ⟨b,hb,?_⟩
    intro i y j hj
    rw [show j=0 by omega,norm_iteratedFDeriv_zero,inverse_drift,Pi.neg_apply,norm_neg]
    exact (he i _).value
  | succ n ih =>
    obtain ⟨b,hb,he⟩ := ih
    obtain ⟨c,hc,hg⟩ := h.norm (n+1)
    obtain ⟨B,hB,hB'⟩ := rate_bounded w.nonneg hb
    have hm := count_nn (n+1)
    let d := 2 * (1 + count (n+1)*(B+1)^(n+1))
    have hd : 0 ≤ d := by unfold d;positivity
    refine ⟨_,rate_add hb (rate_scale hd hc),?_⟩
    intro i y j hj
    by_cases e : j=n+1
    · rw [e]
      exact (next (h.smooth i) (hs i) (inverse_drift x i) (hf i) (hg i)
        ((he i y).mono le_rfl (hB' i))).trans (le_add_of_nonneg_left (he i).nonneg)
    exact (he i y _ (by omega)).trans (le_add_of_nonneg_right (mul_nonneg hd (hg i).nonneg))

end HaefligerThurston.ThinArray.Slit.Analysis
