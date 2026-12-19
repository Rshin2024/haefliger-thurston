import SlitInverse

/-!
# An explicit high-order bound for the inverse displacement

A single first-derivative threshold suffices in every order. The
linear coefficient can depend on a prescribed upper bound for d.
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Slit.Analysis
open Rapid
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {u v : E → E} {d D : ℝ} {C : ℕ → ℝ}

def price (D : ℝ) (C : ℕ → ℝ) : ℕ → ℝ
  | 0 => C 0
  | n+1 => price D C n + 2 * (1 + count (n+1)*(D*price D C n+1)^(n+1)) * C (n+1)

lemma price_nn (hD : 0 ≤ D) (hC : ∀ n, 0 ≤ C n) (n : ℕ) : 0 ≤ price D C n := by
  induction n with
  | zero => exact hC _
  | succ n ih =>
    rw [price]
    have he := hC (n+1)
    have hn := count_nn (n+1)
    positivity

theorem inverse_price (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (he : v = -(u ∘ (v+id))) (hC : ∀ n, 0 ≤ C n) (hd : 0 ≤ d) (hD : d ≤ D)
    (hh : d*C 1 ≤ 1/2) (h : ∀ n, Size u n (d*C n)) (n : ℕ) :
    Size v n (d * price D C n) := by
  have hf (z : E) : ‖fderiv ℝ u z‖ ≤ 1/2 := by
    rw [← norm_iteratedFDeriv_one]
    exact (h 1 z 1 le_rfl).trans hh
  induction n with
  | zero =>
    intro y j hj
    rw [show j = 0 by omega,norm_iteratedFDeriv_zero,he,Pi.neg_apply,norm_neg]
    exact (h 0 _).value
  | succ n ih =>
    have hn := price_nn (hd.trans hD) hC n
    have h₀ := hC (n+1)
    have h₁ := count_nn (n+1)
    have h₂ := hd.trans hD
    intro y j hj
    rw [price,mul_add]
    by_cases e : j=n+1
    · rw [e]
      apply le_add_of_nonneg_of_le (mul_nonneg hd hn)
      apply (next hu hv he hf (h (n+1)) ((ih y).mono le_rfl
        (mul_le_mul_of_nonneg_right hD hn))).trans_eq
      ring
    exact (ih y _ (by omega)).trans (le_add_of_nonneg_right (by positivity))

abbrev fee (C : ℕ → ℝ) := price 1 C

lemma fee_nn (hC : ∀ n, 0 ≤ C n) (n : ℕ) : 0 ≤ fee C n := price_nn zero_le_one hC n

theorem inverse_fee (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (he : v = -(u ∘ (v+id))) (hC : ∀ n, 0 ≤ C n) (hd : 0 ≤ d) (hd' : d ≤ 1)
    (hh : d*C 1 ≤ 1/2) (h : ∀ n, Size u n (d*C n)) (n : ℕ) :
    Size v n (d * fee C n) :=
  inverse_price hu hv he hC hd hd' hh h n

end HaefligerThurston.ThinArray.Slit.Analysis
