import PlaceRelabelCanonical

/-!
# Slot-dependent linear changes of spatial coordinates on smooth arrays
-/

noncomputable section
namespace HaefligerThurston.Placement.Linear.Initial
open Rapid ThinArray AffinePlot Set Real Filter Metric
open ThinArray.Internal (moderate_raise moderate_smaller)
open ThinArray.Internal.Comparison (varying_at)

variable {I E F X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup X] [NormedSpace ℝ X]
  {a b : Weight I} {w : Witness a} {v : Witness b} {n : ℕ}
  {f : I → E → F}

lemma pre (h : Field w f) (L : I → X →L[ℝ] E)
    (he : Moderate w.val (fun i => ‖L i‖)) : Field w (fun i => f i ∘ L i) := by
  refine ⟨fun i => (h.smooth i).comp (L i).contDiff,?_⟩
  intro k
  obtain ⟨c,hc,hf⟩ := h.norm k
  have hk := ((he.add_one w.nonneg).pow k).cost hc (fun i => (hf i 0).nonneg)
  refine ⟨_,hk,?_⟩
  intro i x j hj
  rw [(L i).iteratedFDeriv_comp_right (h.smooth i) x (by simp)]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,Pi.mul_apply,mul_comm _ (c i)]
  exact mul_le_mul (hf i _ j hj)
    ((pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_right zero_le_one) _).trans
      (pow_le_pow_right₀ (le_add_of_nonneg_left (norm_nonneg _)) hj))
    (by positivity) (hf i 0).nonneg

lemma post (h : Field w f) (L : I → F →L[ℝ] X)
    (he : Moderate w.val (fun i => ‖L i‖)) : Field w (fun i => L i ∘ f i) := by
  refine ⟨fun i => (L i).contDiff.comp (h.smooth i),?_⟩
  intro k
  obtain ⟨c,hc,hf⟩ := h.norm k
  refine ⟨_,he.cost hc (fun i => (hf i 0).nonneg),?_⟩
  intro i x j hj
  exact ((L i).norm_iteratedFDeriv_comp_left (h.smooth i).contDiffAt (by simp)).trans
    (mul_le_mul_of_nonneg_left (hf i x j hj) (norm_nonneg _))

lemma product_cost (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (L : I → E →L[ℝ] F) (he : Moderate w.val (fun i => ‖L i‖)) :
    Moderate w.val (fun i => ‖(ContinuousLinearMap.id ℝ X).prodMap (L i)‖) := by
  apply moderate_smaller (he.add_one w.nonneg) (fun _ => norm_nonneg _)
  intro i
  apply ContinuousLinearMap.opNorm_le_bound _ ((he.add_one w.nonneg).1 i)
  intro z
  change ‖(z.1,L i z.2)‖ ≤ (‖L i‖+1) * ‖z‖
  rw [Prod.norm_def]
  exact max_le ((norm_fst_le z).trans (le_mul_of_one_le_left (norm_nonneg _)
    (le_add_of_nonneg_left (norm_nonneg _)))) (((L i).le_opNorm _).trans
      (mul_le_mul (le_add_of_nonneg_right zero_le_one) (norm_snd_le z)
        (norm_nonneg _) (by positivity)))

theorem varying_change (e : I → E ≃L[ℝ] F) {p : I → Point n → Diff E} (h : Varying w p)
    (hu : Moderate w.val (fun i => ‖(e i).toContinuousLinearMap‖))
    (hz : Moderate w.val (fun i => ‖(e i).symm.toContinuousLinearMap‖))
    (hv : ∀ᶠ i in cofinite, v.val i ≤ w.val i) :
    Varying v (fun i t => linearChange (e i) (p i t)) := by
  apply varying_at (u:=w) _ hv
  obtain ⟨u,hf,he⟩ := h
  have ha := pre hf _ (product_cost (w:=w) (Param n)
    (fun i => (e i).symm.toContinuousLinearMap) hz)
  refine ⟨_,post ha _ hu,?_⟩
  filter_upwards [he] with i hi
  intro t x
  change e i (u i (t.val,(e i).symm x)) = move (linearChange (e i) (p i t)) x
  rw [hi,linear_move]
  rfl

def shrink (D P : Type) [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ D] [FiniteDimensional ℝ P]
    (t : ℝ) : Space D P ≃L[ℝ] ((ℝ × D) × P) :=
  (scaling D P (-t)).trans (regroup D P)

variable {D P : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

lemma shrink_apply (t : ℝ) (z : Space D P) :
    shrink D P t z = (exp (-t) • (z.1,z.2.1),z.2.2) := rfl

lemma expand_apply (t : ℝ) (z : (ℝ × D) × P) :
    (shrink D P t).symm z = (exp t * z.1.1,exp t • z.1.2,z.2) := by
  rw [shrink,ContinuousLinearEquiv.symm_trans_apply,scaling_inverse,neg_neg]
  rfl

lemma shrink_norm (t : ℝ) : ‖(shrink D P t).toContinuousLinearMap‖ ≤ exp |t| := by
  apply ContinuousLinearMap.opNorm_le_bound _ (exp_pos _).le
  intro z
  have e := (scaling D P (-t)).toContinuousLinearMap.le_opNorm z
  have h := e.trans (mul_le_mul_of_nonneg_right (scaling_norm _) (norm_nonneg _))
  rw [abs_neg] at h
  change ‖shrink D P t z‖ ≤ _
  rw [shrink_apply]
  change ‖scaling D P (-t) z‖ ≤ _ at h
  rw [scaling_apply] at h
  simpa only [Prod.norm_def,Prod.smul_mk,smul_eq_mul,max_assoc] using h

lemma expand_norm (t : ℝ) : ‖(shrink D P t).symm.toContinuousLinearMap‖ ≤ exp |t| := by
  apply ContinuousLinearMap.opNorm_le_bound _ (exp_pos _).le
  intro z
  have h := ((scaling D P t).toContinuousLinearMap.le_opNorm ((regroup D P).symm z)).trans
    (mul_le_mul_of_nonneg_right (scaling_norm _) (norm_nonneg _))
  change ‖(shrink D P t).symm z‖ ≤ _
  rw [expand_apply]
  change ‖scaling D P t ((regroup D P).symm z)‖ ≤ _
  exact h.trans_eq (congrArg (fun r => exp |t| * r) (show ‖(regroup D P).symm z‖ = ‖z‖ by
    change ‖(z.1.1,z.1.2,z.2)‖ = ‖z‖
    simp only [Prod.norm_def,max_assoc]))

end HaefligerThurston.Placement.Linear.Initial
