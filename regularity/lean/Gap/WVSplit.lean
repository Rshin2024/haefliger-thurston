import Gap.WCore

/-! Separating the first Lebesgue coordinate and integrating in either order. -/
noncomputable section
namespace Gap.W
open MeasureTheory

variable {n : ℕ}

def consEquiv (n : ℕ) : ℝ × X n ≃ᵐ X (n+1) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm

lemma consEquiv_apply (z : ℝ × X n) : consEquiv n z = Fin.cons z.1 z.2 :=
  Fin.insertNth_zero' z.1 z.2

lemma cons_volume (n : ℕ) :
    MeasurePreserving (consEquiv n) (volume.prod volume) volume :=
  (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm

lemma integrable_cons {f : X (n+1) → ℝ} (hf : Integrable f volume) :
    Integrable (fun z : ℝ × X n => f (Fin.cons z.1 z.2)) (volume.prod volume) := by
  have h := ((cons_volume n).integrable_comp_emb (consEquiv n).measurableEmbedding).mpr hf
  simpa only [Function.comp_def, consEquiv_apply] using h

lemma integral_cons_prod (f : X (n+1) → ℝ) :
    (∫ x, f x) = ∫ z : ℝ × X n, f (Fin.cons z.1 z.2) ∂volume.prod volume := by
  simpa only [consEquiv_apply] using ((cons_volume n).integral_comp' f).symm

lemma integral_cons (f : X (n+1) → ℝ) (hf : Integrable f volume) :
    (∫ x, f x) = ∫ y, ∫ t : ℝ, f (Fin.cons t y) :=
  (integral_cons_prod f).trans (integral_prod_symm _ (integrable_cons hf))

lemma integral_cons' (f : X (n+1) → ℝ) (hf : Integrable f volume) :
    (∫ x, f x) = ∫ t : ℝ, ∫ y, f (Fin.cons t y) :=
  (integral_cons_prod f).trans (integral_prod _ (integrable_cons hf))

end Gap.W
