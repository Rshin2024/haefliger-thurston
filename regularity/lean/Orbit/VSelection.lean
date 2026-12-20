import Mathlib.MeasureTheory.Integral.IntegrableOn
import Orbit.VLimit
import Orbit.VFatou
import Orbit.VTrunc

/-! # Selection of one column for every scalar row at once -/

namespace HTOrbit.V
open MeasureTheory
open scoped ENNReal

/-- Compress the rows on exceptional sets of summable measure. The integrated
loss is small enough to keep a large identity coordinate on the chosen set.
All remaining row costs are controlled at one anchor, on one subsequence. -/
theorem selection (G J : Type) [Group G] [Countable G] [Countable J] :
    Selection G J := by
  intro s K h S hS h0 hfin ε he
  have ha : 0 < ENNReal.ofReal (ε / 8) * s.μ S :=
    ENNReal.mul_pos_iff.mpr ⟨ENNReal.ofReal_pos.mpr (by linarith), h0⟩
  obtain ⟨t, ht, hsum⟩ := tiny_budget J _ ha
  choose E hE hsize w hw hbound using fun j => h.low j (t j) (ht j)
  let b := trunc s K h hS E hE
  have loss (m : ℕ) : (∫⁻ x, b.loss m x ∂s.μ) ≤ ENNReal.ofReal (ε / 4) * s.μ S := by
    have hn : (∑' j, s.μ (E j)) ≤ ENNReal.ofReal (ε / 8) * s.μ S :=
      (ENNReal.tsum_le_tsum hsize).trans hsum
    refine (b.loss_bound hE m).trans ?_
    rw [two_mul]
    refine (add_le_add hn hn).trans_eq ?_
    rw [← add_mul, ← ENNReal.ofReal_add (by linarith) (by linarith),
      show ε / 8 + ε / 8 = ε / 4 by linarith]
  let D (j : J) (m : ℕ) := h.lowCost j (E j) (b.P m)
  have hD (j : J) (m : ℕ) : Measurable (D j m) :=
    h.lowCost_meas j _ (hE j) (b.P_square m)
  have bd (j : J) : ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ m, (∫⁻ x, D j m x ∂s.μ) ≤ C :=
    ⟨_, (hw j).lintegral_lt_top, fun m =>
      h.lowCost_bound j _ (hE j) _ (hbound j) (b.P_square m) (b.P_norm m)⟩
  obtain ⟨x, hx, φ, hφ, hd, hc⟩ :=
    select_anchor S hS h0 hfin ε he b.loss D b.loss_meas hD loss bd
  exact ⟨x, b.limit h ε he x hx φ hφ hd hc⟩

end HTOrbit.V
