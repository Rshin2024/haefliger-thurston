import FirstOrder.CCriterion
import FirstOrder.SCompare

/-! # Evaluation of the finite relation by the geometric comparison -/

namespace HTFirst

theorem Relation.evaluate {n p : ℕ} [NeZero n] {I : Type} [Countable I]
    {z : (X n I).complex.cycles p} (R : Relation n p I z)
    (low : Lower n p) (hp : 0 < p) :
    z.val ∈ (X n I).complex.bounds p :=
  R.evaluate_of_comparison low hp S.comparison

end HTFirst
