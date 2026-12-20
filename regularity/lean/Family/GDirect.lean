import Family.GHomology
import Family.GReverse
import Family.MStrong
import FiniteDirect.EvenDirect
import FiniteDirect.RecoveryFinal
import FiniteDirect.Nonextension

/-! # The geometric consequence of a nonbounding bar torus in dimension 2d -/
noncomputable section
namespace HTFamily.G
open FiniteOrderTools
open scoped Topology

abbrev Space (d : ℕ) := @PlainFiniteHaefliger.Framed (reg d) (2*d)
abbrev origin (d : ℕ) : Space d := @PlainFiniteHaefliger.basepoint (reg d) (2*d)

variable {d : ℕ} [NeZero d]

theorem through_succ (d : ℕ) [NeZero d] :
    @PlainFiniteHaefliger.QuestionAt (reg d) (2*d) :=
  PlainFiniteHaefliger.even_through_succ d

theorem obstruction (h : M.Conclusion d) (x : Space d) :
    ¬ ∀ i ≤ 2*d+2, Subsingleton (π_ i (Space d) x) := by
  let _ := reg d
  intro hc
  have hn : 0 < 2*d := by have := NeZero.pos d; omega
  have free := FiniteDirect.Recovery.acyclic_of_connectivity (2*d) (2*d+2) hn x hc
  exact joint_nonzero h (HTFamily.Reverse.transport_of_free_direct free)

theorem nontrivial (h : M.Conclusion d) (x : Space d) :
    Nontrivial (π_ (2*d+2) (Space d) x) := by
  rw [← not_subsingleton_iff_nontrivial]
  intro he
  apply obstruction h x
  intro i hi
  rcases hi.eq_or_lt with e|e
  · rw [e]
    exact he
  exact through_succ d x i (by omega)

theorem sphere (h : M.Conclusion d) :
    ∃ f : C(↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (2*d+3))) 1),Space d),
      ¬ ∃ g : C(↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin (2*d+3))) 1),Space d),
          ∀ z : ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (2*d+3))) 1),
            g ⟨z.val,Metric.sphere_subset_closedBall z.property⟩ = f z := by
  let _ := reg d
  exact FiniteDirect.nonextension (by omega : 0 < 2*d+2) (origin d)
    (nontrivial h (origin d))

end HTFamily.G
