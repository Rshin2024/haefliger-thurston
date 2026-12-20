import Gap.WCore

/-! # The independent-coordinate probability distribution -/
noncomputable section
namespace Gap.W
open Critical.Spectral MeasureTheory

variable {δ e b : ℝ} {n r : ℕ} {S : ScalarData δ e}

structure Family (S : ScalarData δ e) (n r : ℕ) (b : ℝ) where
  g : (Fin n → S.I) → E n ≃ₜ E n
  good : ∀ i, Good r b (g i)
  agree : ∀ i y, ‖y‖ ≤ 3 → (g i).symm y = xy (fun j => S.A (i j)) y

namespace Family
variable (G : Family S n r b)

def distn : Distribution (E n ≃ₜ E n) where
  ι := Fin n → S.I
  actor := G.g
  w _ := (Fintype.card (Fin n → S.I) : ℝ)⁻¹
  nonneg _ := by positivity
  mass := by
    have h : (Fintype.card (Fin n → S.I) : ℝ) ≠ 0 := by positivity
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_inv_cancel₀ h]

def op : Hn n →L[ℝ] Hn n :=
  ∑ i : Fin n → S.I, (Fintype.card (Fin n → S.I) : ℝ)⁻¹ •
    halfDensity volume (G.g i) (G.good i).forward_one (G.good i).inverse_one

end Family
end Gap.W
