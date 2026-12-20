import Peak.AMetric
import Peak.AMass
import Peak.AFlat

/-! Uniform bounds for the first-moment coefficients, also at zero mass. -/
noncomputable section
namespace Peak.A
open scoped Classical

variable {d : Shape}

theorem coeff_bound {C : ℝ} (hc : 1 ≤ C) {g : Maps d} (hg : uniformD g) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {ι L : Type} [Fintype ι] [Fintype L] {P : Packet d ι L}
      {f A e m}, TestOK f A e m C P → ∀ l i a, a = e ∨ P.t l a < 1 →
        |coeff P l g i a| ≤ K * P.t l a := by
  obtain ⟨D, hD, hd⟩ := tdot_first hg.good
  have hK := one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left hD) hc
  refine ⟨(D+1)*C, hK, ?_⟩
  intro ι L _ _ P f A e m h l i a ha
  have ht := h.pos l a
  rcases (mass_nonneg h l).eq_or_lt with hz | hp
  · rw [coeff, ← hz, div_zero, abs_zero]
    exact mul_nonneg (zero_le_one.trans hK) ht.le
  rw [coeff, abs_div, abs_of_pos hp, div_le_iff₀ hp]
  have hv := hd (h.regular i l a) (h.first i l a ha)
    (((mass_lim h l).const_mul C).mul_const (P.t l a))
  refine hv.trans ?_
  calc
    D * (C * mass P l * P.t l a) ≤ (D+1) * (C * mass P l * P.t l a) :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (mul_nonneg (mul_nonneg (zero_le_one.trans hc) hp.le) ht.le)
    _ = _ := by ring

end Peak.A
