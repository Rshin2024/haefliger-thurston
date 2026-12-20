import Pair.QPoint

/-! Uniform summed energy on each truncated set of source covectors. -/
noncomputable section
namespace HTPair
open MeasureTheory Set
open scoped ENNReal
variable {d : Shape} {G : Type} [Group G] {F : Fin d.p → G} {flatG : G → Prop}

namespace Coeffs
variable {P : Dynamics d G} (D : Coeffs P F flatG)

variable [Countable G]
open scoped Classical

theorem low_sum (j : G × Fin d.p) (δ : ℝ) (hd : 0 < δ) :
    ∃ B : ℝ≥0∞, B < ∞ ∧ ∀ S : Finset G,
      (∑ a ∈ S, ∫⁻ x, if P.space.first x a ∧ δ ≤ ‖x.2‖ then
        ENNReal.ofReal ((D.Kraw j x a)^2) else 0 ∂P.measure) ≤ B := by
  obtain ⟨B,hB,hs⟩ := D.energy_sum j
  refine ⟨ENNReal.ofReal (price d δ)*B, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hB, ?_⟩
  intro S
  refine le_trans ?_ (mul_le_mul_right (hs S) (ENNReal.ofReal (price d δ)))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  refine (lintegral_mono (D.pay_bound j a δ hd)).trans_eq ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    P.cov_subst a (P.extend_meas (D.energy_meas j a)),
    P.extend_integral (D.energy_meas j a)]

#print axioms low_sum

end Coeffs
end HTPair
