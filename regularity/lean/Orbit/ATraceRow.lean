import Orbit.VPoly
import Orbit.VHilbert

/-! Row estimates for rectangular contractions acting on real square-summable families. -/

namespace HTOrbit.V

open ContinuousLinearMap

variable {I J : Type} {U : H I →L[ℝ] H (J × I)}

/-- The total squared row norm over the first `k` residual powers is at most one. -/
theorem trace_row (hU : ‖U‖ ≤ 1) (k : ℕ) (j : J) (a : I) :
    (∑ i ∈ Finset.range k, ‖adjoint (U.comp (iterate U i)) (δ (j, a))‖ ^ 2) ≤ 1 := by
  simpa only [adjoint_comp, comp_apply, adjoint_iterate, iterate_commute,
    adjoint_adjoint, norm_δ, one_pow] using sum_le (adjoint_contract hU) k (δ (j, a))

/-- Every residual power preserves a vanishing output coordinate. -/
theorem trace_off (j : J) (a : I) (hoff : ∀ w, U w (j, a) = 0) (i : ℕ) :
    adjoint (U.comp (iterate U i)) (δ (j, a)) = 0 := by
  apply ext_inner_right ℝ
  intro w
  rw [adjoint_inner_left, δ_inner, comp_apply, hoff, inner_zero_left]

end HTOrbit.V
