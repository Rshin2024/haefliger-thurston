import Gap.FLetters
import Gap.PResult
import Gap.LMoment
import Gap.WAverage
import Gap.QLocal

/-! # Local commutators without an external spectral premise -/
noncomputable section
namespace Gap
open Critical MeasureTheory

theorem scalar : ScalarCriterion :=
  Local.from_bounds (@letters_exists) powerTrace_bound

theorem all_averages (n r : ℕ) (hn : 0 < n) :
    Averages (volume : Measure (EuclideanSpace ℝ (Fin n))) r :=
  local_average scalar n r hn

theorem local_fixed (n r : ℕ) (hn : 0 < n) (hr : 1 ≤ r) :
    FixedLocal (EuclideanSpace ℝ (Fin n)) r := by
  let _ : NeZero n := ⟨hn.ne'⟩
  exact fixed (Fin n) hr (all_averages n r hn)

#print axioms scalar
#print axioms all_averages
#print axioms local_fixed

end Gap
