import Gap.RAggregate
import Gap.RSigned
import Gap.RZero
import Gap.RFixed

/-! # Uniform contribution of the near-parabolic word matrices

For every sufficiently large scale, the bound is simultaneous for all allowed
denominators and finite sets. The only analytic input is the two individual
trace estimates in R.Scalar. -/
namespace Gap
open Filter

theorem near_sum : ∀ᶠ X : ℝ in atTop, NearSum X := by
  filter_upwards [eventually_ge_atTop 10, R.div_bound] with X hX hb
  intro N D hd hD hs S hg
  exact R.aggregate hX hd (R.zero_sum hX hd hD hb hs) (R.fixed_sum hX hd hD hb hs) S hg

#print axioms near_sum

end Gap
