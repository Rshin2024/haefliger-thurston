import FourierGaugeProduct
/-!
# Small periodic perturbations are oriented lifts
-/
noncomputable section
namespace HaefligerThurston.Fourier.Gauge
open Rapid
open scoped Topology ContDiff NNReal

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n m k r j : ℕ} {a b c d C : ℝ} {f : E → F} {x y : E → E}

open AffinePlot.Sheets Smooth Prefix Prefix.Torus

variable [CompleteSpace E] [Nontrivial E]

lemma perturb {f : E→E} (h : ContDiff ℝ ∞ f) (e : Size (f-id) 1 (1/2)) :
    ∃ g : E ≃ₜ E, ⇑g=f ∧ ContDiff ℝ ∞ (⇑g.symm) := by
  have he (x : E) : ‖fderiv ℝ (f-id) x‖₊ ≤ (1/2:ℝ≥0) := by
    have a := e x 1 le_rfl
    rw [norm_iteratedFDeriv_one] at a
    exact NNReal.coe_le_coe.mp (by simpa using a)
  obtain ⟨g,hg,_,hi⟩ := Factor.perturbation (h.sub contDiff_id) (by norm_num : (1/2:ℝ≥0)<1) he
  exact ⟨g,funext fun x => by rw [hg,id_eq];abel,hi⟩

omit [CompleteSpace E] [Nontrivial E] in
lemma det_ne {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {f : X→X} (h : ContDiff ℝ ∞ f)
    (g : X ≃ₜ X) (e : ⇑g=f) (u : ContDiff ℝ ∞ (⇑g.symm)) (x : X) :
    (fderiv ℝ f x).det ≠ 0 := by
  have he : g.symm ∘ f = id := by rw [←e];exact funext (fun _ => g.symm_apply_apply _)
  have hq := det_product u h x
  rw [he,det_id] at hq
  exact (mul_ne_zero_iff.mp (hq ▸ one_ne_zero : _ ≠ (0:ℝ))).2

lemma perturb_positive [FiniteDimensional ℝ E] {f : E→E}
    (h : ContDiff ℝ ∞ f) (v : Size (f-id) 1 (1/2)) : Positive f := by
  intro x
  let F := fun t : ℝ => id + t • (f-id)
  let d := fun t : ℝ => (fderiv ℝ (F t) x).det
  have u : ContDiff ℝ ∞ (f-id) := h.sub contDiff_id
  have hs (t : ℝ) : ContDiff ℝ ∞ (F t) := contDiff_id.add (contDiff_const.smul u)
  have he (t : ℝ) : fderiv ℝ (F t) x =
      fderiv ℝ id x + t • fderiv ℝ (f-id) x := by
    have h' := u.differentiable (by simp) x
    unfold F;rw [fderiv_add differentiableAt_id (h'.const_smul _),
      fderiv_const_smul h']
  have hd : Continuous d :=
    ContinuousLinearMap.continuous_det.comp (show Continuous (fun t => fderiv ℝ (F t) x) by
      simp_rw [he];exact continuous_const.add (continuous_id.smul continuous_const))
  have h₀ : d 0=1 := by simp only [d,F,zero_smul,add_zero];exact det_id x
  have h₁ : d 1=(fderiv ℝ f x).det := by simp [d,F]
  by_contra! hneg
  have e : (0:ℝ) ∈ Set.Icc (d 1) (d 0) := by rw [h₀,h₁];exact ⟨hneg,zero_le_one⟩
  obtain ⟨t,ht,eq⟩ := intermediate_value_Icc' zero_le_one hd.continuousOn e
  have ht' : Size (F t-id) 1 (1/2) := by
    unfold F;rw [add_sub_cancel_left]
    intro z i hi
    rw [iteratedFDeriv_const_smul_apply (u.of_le (by simp)).contDiffAt,norm_smul,
      Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (v z i hi)
  obtain ⟨g,hg,hh⟩ := perturb (hs _) ht'
  exact det_ne (hs _) g hg hh x eq

variable {ι : Type} [Fintype ι] [Nonempty ι]

theorem lift {f : Space ι→Space ι} (h : ContDiff ℝ ∞ f)
    (v : Size (f-id) 1 (1/2)) (q : ∀ z : AffinePlot.Sheets.Deck ι, Commutes z.val f) :
    ∃ g : Lifts ι, action g=f := by
  obtain ⟨g,hg,hi⟩ := perturb h v
  subst f
  exact ⟨⟨g.toEquiv,h,hi,q,perturb_positive h v⟩,rfl⟩

end HaefligerThurston.Fourier.Gauge
