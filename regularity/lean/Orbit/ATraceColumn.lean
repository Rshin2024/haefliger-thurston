import Orbit.VPoly
import Orbit.VHilbert
import Orbit.ATraceSq

namespace HTOrbit.V

/-- Bound the loss at a diagonal entry by the energy of the corresponding columns. -/
theorem trace_column {I J : Type} {U : H I →L[ℝ] H (J × I)}
    (hU : ‖U‖ ≤ 1) (k : ℕ) (o : I) :
    ENNReal.ofReal (1 - entry (iterate U k) o o) ≤
      2 * ∑' a : I, ∑' j : J, ∑ i ∈ Finset.range k,
        ENNReal.ofReal ((entry (U.comp (iterate U i)) (j, a) o)^2) := by
  have hl := trace_loss hU k (norm_δ o)
  rw [inner_δ] at hl
  refine (ENNReal.ofReal_le_ofReal hl).trans_eq ?_
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _), ENNReal.tsum_comm]
  simp_rw [Summable.tsum_finsetSum (fun _ _ ↦ ENNReal.summable)]
  apply congrArg (2 * ·)
  exact Finset.sum_congr rfl fun i _ ↦ (trace_prod (U (iterate U i (δ o)))).symm

end HTOrbit.V
