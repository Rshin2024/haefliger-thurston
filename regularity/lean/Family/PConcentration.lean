import Family.WBase
import Disproof.PHigh

/-! Simultaneous control on the product of the marked-cell laws. -/
namespace HTFamily.P
open Filter

variable {d : ℕ}

theorem card_cell (d n : ℕ) : (Fintype.card (Cell d n) : ℝ) = wh n ^ (16*d) := by
  simp only [Cell, I, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, wh]
  rw [← pow_mul ((2:ℝ)^n), show 8*(2*d) = 16*d by omega]

/-- For any fixed precision a single assignment works for all tests at once.
The bound is uniform over the choice of finite mark space and test family. -/
theorem wave_concentration [NeZero d] (L b ε : ℝ) (hb : 0 < b) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (Ω T : Type) [Fintype Ω] [Nonempty Ω] [Fintype T]
        (F : T → (Cell d n → Ω) → ℝ),
      (Fintype.card T : ℝ) ≤ Real.exp (L * wh n ^ (12*d+1)) →
      (∀ t a a' i, (∀ j, j ≠ i → a j = a' j) →
        |F t a - F t a'| ≤ b * (wh n ^ (16*d))⁻¹) →
      ∃ a, ∀ t, |F t a - avg (F t)| ≤ ε := by
  have hw : Tendsto wh atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  filter_upwards [hw.eventually (eventually_ge_atTop 1),
    hw.eventually (eventually_ge_atTop (1/(2*b))),
    hw.eventually (eventually_gt_atTop (4*b^2*(1+L))),
    hw.eventually (eventually_ge_atTop ε⁻¹)] with n h₁ h₂ h₃ h₄
  intro Ω T instΩ nonemptyΩ instT F htests hdiff
  have hdim : 2 ≤ 2*d := by have := NeZero.pos d; omega
  have ht : 1 ≤ 2*b*wh n := by
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity : 0 < 2*b)).mp h₂
  have ht' : (wh n)⁻¹ ≤ ε :=
    (inv_le_comm₀ (zero_lt_one.trans_le h₁) he).mpr h₄
  have h := HTNegative.P.high_selection (2*d) (wh n) L b F hdim h₁ hb ht h₃
  rw [show 8*(2*d) = 16*d by omega, show 6*(2*d)+1 = 12*d+1 by omega] at h
  obtain ⟨a,ha⟩ := h (card_cell d n) htests hdiff
  exact ⟨a, fun t => (ha t).trans ht'⟩

end HTFamily.P
