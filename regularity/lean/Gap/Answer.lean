import Gap.Perfect
import Endpoint.EGeometry
import Endpoint.ESphere

/-! # The extra degree of connectivity at every positive integer order -/
noncomputable section
namespace FinitePerfect
open scoped Topology

theorem question_at (n r : ℕ) (hn : 0 < n) (hr : 1 ≤ r) :
    @PlainFiniteHaefliger.QuestionAt ⟨r-1⟩ n :=
  HTEndpoint.one_more_of_H1 n r hn hr (H_one n r hn hr)

/-- Connectivity through one more than the codimension at every basepoint. -/
theorem connectivity (n r : ℕ) (hn : 0 < n) (hr : 1 ≤ r)
    (x : @PlainFiniteHaefliger.Framed ⟨r-1⟩ n) (i : ℕ) (hi : i ≤ n+1) :
    Subsingleton (π_ i (@PlainFiniteHaefliger.Framed ⟨r-1⟩ n) x) :=
  question_at n r hn hr x i hi

/-- Every continuous map of a round sphere in this range extends to its ball. -/
theorem extension (n r : ℕ) (hn : 0 < n) (hr : 1 ≤ r)
    (i : ℕ) (hi : i ≤ n+1)
    (f : C(↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (i+1))) 1),
      @PlainFiniteHaefliger.Framed ⟨r-1⟩ n)) :
    ∃ g : C(↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin (i+1))) 1),
      @PlainFiniteHaefliger.Framed ⟨r-1⟩ n),
      ∀ z : ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (i+1))) 1),
        g ⟨z.val, Metric.sphere_subset_closedBall z.property⟩ = f z :=
  HTEndpoint.round_of_question n r hn (question_at n r hn hr) i hi f

/-- In dimension one the extra degree gives the entire range 2n. -/
theorem line (r : ℕ) (hr : 1 ≤ r)
    (x : @PlainFiniteHaefliger.Framed ⟨r-1⟩ 1) (i : ℕ) (hi : i ≤ 2) :
    Subsingleton (π_ i (@PlainFiniteHaefliger.Framed ⟨r-1⟩ 1) x) :=
  connectivity 1 r (by decide) hr x i hi

/-- Explicit order-two specialization. The record ⟨1⟩ stores the predecessor
of the differentiability order. -/
theorem line_C2
    (x : @PlainFiniteHaefliger.Framed ⟨1⟩ 1) (i : ℕ) (hi : i ≤ 2) :
    Subsingleton (π_ i (@PlainFiniteHaefliger.Framed ⟨1⟩ 1) x) :=
  line 2 (by decide) x i hi

theorem line_C2_extension (i : ℕ) (hi : i ≤ 2)
    (f : C(↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (i+1))) 1),
      @PlainFiniteHaefliger.Framed ⟨1⟩ 1)) :
    ∃ g : C(↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin (i+1))) 1),
      @PlainFiniteHaefliger.Framed ⟨1⟩ 1),
      ∀ z : ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (i+1))) 1),
        g ⟨z.val, Metric.sphere_subset_closedBall z.property⟩ = f z :=
  extension 1 2 (by decide) (by decide) i hi f

theorem critical_line : PlainFiniteHaefliger.CriticalLine :=
  question_at 1 2 (by decide) (by decide)

#print axioms question_at
#print axioms connectivity
#print axioms extension
#print axioms line
#print axioms line_C2
#print axioms line_C2_extension
#print axioms critical_line

end FinitePerfect
