import Gap.WVSplit

/-! # Integrating the one-coordinate estimates in opposite orders -/

noncomputable section
namespace Gap.W
open MeasureTheory

variable {n : ℕ} {f : X (n+1) → ℝ} {H : ℝ → X n → ℝ}

/-- Integrate the contraction of all remaining coordinates and interchange
the two integrations to prepare for the first-coordinate inequality. -/
lemma product_rest_le
    (hf : Integrable (fun x => f x ^ 2) volume)
    (hH : Integrable (fun z : ℝ × X n => H z.1 z.2 ^ 2) (volume.prod volume))
    (h : ∀ t, (∫ y, H t y ^ 2) ≤ ∫ y, f (Fin.cons t y) ^ 2) :
    (∫ y, ∫ t, H t y ^ 2) ≤ ∫ x, f x ^ 2 := by
  rw [integral_cons' _ hf, ← integral_prod_symm _ hH, integral_prod _ hH]
  exact integral_mono hH.integral_prod_left (integrable_cons hf).integral_prod_left h

/-- Integrate the estimate on the first coordinate, retaining the finite
sum of squared low-frequency components. -/
lemma product_line_le {J : Type} [Fintype J] (e : ℝ) (P : J → X n → ℝ)
    (hf : Integrable (fun x => f x ^ 2) volume)
    (hH : Integrable (fun z : ℝ × X n => H z.1 z.2 ^ 2) (volume.prod volume))
    (hP : ∀ j, Integrable (fun y => P j y ^ 2) volume)
    (h : ∀ y, (∫ t : ℝ, f (Fin.cons t y) ^ 2) ≤
      e^2 * (∫ t, H t y ^ 2) + ∑ j, P j y ^ 2) :
    (∫ x, f x ^ 2) ≤ e^2 * (∫ y, ∫ t, H t y ^ 2) + ∑ j, ∫ y, P j y ^ 2 := by
  have hi := hH.integral_prod_right.const_mul (e^2)
  have hj := integrable_finsetSum Finset.univ (f := fun j y => P j y ^ 2) (fun j _ => hP j)
  rw [integral_cons _ hf]
  apply (integral_mono (integrable_cons hf).integral_prod_right (hi.add hj) h).trans_eq
  rw [integral_add' hi hj, integral_const_mul, integral_finsetSum _ (fun j _ => hP j)]

end Gap.W
