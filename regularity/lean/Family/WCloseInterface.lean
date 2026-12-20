import Family.WBounds

noncomputable section
namespace HTFamily
open Metric Filter MeasureTheory

def WaveClose (d : ℕ) : Prop :=
  ∀ C a L : ℝ, 1 ≤ C → 0 < a → 1 ≤ L →
    ∃ b : ℝ, 1 ≤ b ∧
      ∀ {x : E d} {r β : ℝ} {n : ℕ} {G : Grid d n},
      GridData x r β a L G →
      ∀ (z : Cell d n → Tone d), (∀ i, Valid n (z i)) →
      ∀ f g : D d, ctrl C f → ctrl C g →
      ∀ y, dist (f y) (g y) ≤ (wh n ^ 12)⁻¹ →
        ‖fderiv ℝ (f : E d → E d) y - fderiv ℝ (g : E d → E d) y‖ ≤ (wh n ^ 6)⁻¹ →
        |G.wave z 0 (f y) - G.wave z 0 (g y)| ≤ b * (wh n)⁻¹ ∧
        ∀ i, ‖G.tensor z i f y - G.tensor z i g y‖ ≤ b * (wh n)⁻¹

end HTFamily

