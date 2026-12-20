import RowRateSeed

/-!
# Absorbing an order-dependent exponential stage cost

The cost may hold only off a finite exceptional set. Its base and
the starting bound can depend on the derivative order. The exponent
P+3 in the conclusion is independent of that base and bound.
-/

noncomputable section
namespace HaefligerThurston.RowRate
open HaefligerThurston.Summation HaefligerThurston.Assembly HaefligerThurston.Rapid
open Filter Real
variable {u : ℕ → ℝ} {C c : ℝ} {n : ℕ}


variable {Y : Row → ℝ} {P : ℕ}

lemma cost_le_inv {x z : ℝ} (hx : 0 < x) (h : x*z ≤ 1) : z ≤ x⁻¹ := by
  rw [← one_div, le_div_iff₀ hx,mul_comm]
  exact h

namespace Seed
variable (h : Seed u)
include h

theorem cost_eventually (hC : 1 ≤ C) :
    ∀ᶠ q in cofinite, C^(q.2+1) ≤ (sigma u q)⁻¹ :=
  (h.absorb hC).mono (fun q e => cost_le_inv (h.positive q) e)

theorem cost_all (hC : 1 ≤ C) (hc : ∀ ν, u ν*C ≤ 1) (q : Row) :
    C^(q.2+1) ≤ (sigma u q)⁻¹ :=
  cost_le_inv (h.positive q) (h.uniform_absorb hC hc q)

theorem absorb_powers (hC : 1 ≤ C) {i j : ℕ} (hij : j < i) :
    ∀ᶠ q in cofinite, C^(q.2+1) * sigma u q ^ i ≤ sigma u q ^ j := by
  filter_upwards [h.absorb hC] with q e
  have a := h.positive q
  calc
    _ ≤ C^(q.2+1) * sigma u q ^ (j+1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one a.le (h.le_one q) hij)
        (pow_nonneg (zero_le_one.trans hC) _)
    _ = sigma u q * C^(q.2+1) * sigma u q ^ j := by rw [pow_succ]; ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) e

lemma spend (q : Row) (nonneg : 0 ≤ Y q) (h₁ : C^(q.2+1) ≤ (sigma u q)⁻¹)
    (h₂ : Y (q.1,q.2+1) ≤ C^(q.2+1) * (sigma u q)⁻¹^P * Y q) :
    Y (q.1,q.2+1) ≤ (sigma u q)⁻¹^(P+1) * Y q := by
  have hp := h.positive q
  rw [pow_succ']
  exact h₂.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h₁ (by positivity)) nonneg)

theorem growth (P : ℕ) (hC : 1 ≤ C) (nonneg : ∀ q, 0 ≤ Y q)
    (initial : ∃ K : ℝ, ∀ ν, Y (ν,0) ≤ K)
    (step : ∀ᶠ q in cofinite, Y (q.1,q.2+1) ≤ C^(q.2+1) * (sigma u q)⁻¹^P * Y q) :
    ∀ᶠ q in cofinite, Y q ≤ (sigma u q)⁻¹^(P+3) := by
  apply h.eventual_bound (P+1) (P+3) (by omega) initial
  filter_upwards [h.cost_eventually hC, step] with q e k
  exact h.spend q (nonneg q) e k

theorem uniform_growth (P : ℕ) (hC : 1 ≤ C) (hc : ∀ ν, u ν*C ≤ 1)
    (nonneg : ∀ q, 0 ≤ Y q)
    (initial : ∀ ν, Y (ν,0) ≤ (u ν)⁻¹^(P+3))
    (step : ∀ q, Y (q.1,q.2+1) ≤ C^(q.2+1) * (sigma u q)⁻¹^P * Y q) (q : Row) :
    Y q ≤ (sigma u q)⁻¹^(P+3) :=
  h.uniform_bound (P+1) (P+3) (by omega) initial
    (fun z => h.spend z (nonneg z) (h.cost_all hC hc z) (step z)) q

lemma rapid_fraction (n : ℕ) (hn : n ≠ 0) :
    Rates.Rapid Rows.bill (fun q => (sigma u q)^((n:ℝ)⁻¹)) :=
  rapid_root h.grid (fun q => (h.positive q).le) hn

lemma smaller_eventual {a : Row → ℝ} (e : ∀ᶠ q in cofinite, a q ≤ sigma u q) :
    Rates.Rapid Rows.bill a := rate_of_eventual h.grid e

lemma next_smaller {q : Row} : sigma u (q.1,q.2+1) ≤ sigma u q := by
  rw [sigma_succ, Prod.mk.eta, pow_two]
  exact mul_le_of_le_one_right (h.positive _).le (h.le_one _)

end Seed
end HaefligerThurston.RowRate
