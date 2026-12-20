import Pair.SBase

/-! # Summing scalar quadrature and oscillation errors -/
noncomputable section
namespace HTPair.S
open MeasureTheory

theorem avg_error {n : ℕ} (hn : 0 < n) (f g h r : Fin n → ℝ) {η : ℝ}
    (hfg : ∀ k, |f k - g k| ≤ η/2)
    (hgh : ∀ k, |g k - h k| ≤ r k) (hr : avg r ≤ η/2) :
    avg (fun k => |f k - h k|) ≤ η := by
  have hle (k : Fin n) : |f k - h k| ≤ η/2 + r k :=
    (abs_sub_le (f k) (g k) (h k)).trans (add_le_add (hfg k) (hgh k))
  have hc : (Fintype.card (Fin n) : ℝ) ≠ 0 := by
    rw [Fintype.card_fin]
    exact_mod_cast hn.ne'
  calc
    _ ≤ avg (fun k => η/2 + r k) :=
      div_le_div_of_nonneg_right
        (Finset.sum_le_sum (fun k _ => hle k)) (Nat.cast_nonneg _)
    _ = η/2 + avg r := by
      rw [avg, avg, Finset.sum_add_distrib, add_div, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_comm (Fintype.card (Fin n) : ℝ), mul_div_cancel_right₀ _ hc]
    _ ≤ η := (add_le_add le_rfl hr).trans_eq (add_halves η)

theorem band_norm {d : Shape} (y z : E d) (n k : ℕ) :
    ‖band n k • (y-z)‖ = band n k * dist y z := by
  have hp : 0 ≤ band n k := by unfold band wh; positivity
  rw [norm_smul, Real.norm_of_nonneg hp, dist_eq_norm]

end HTPair.S
