import Pair.BRawMeas

/-! The admissible row locus is measurable by countability of finite label tests. -/

namespace HTPair.Coeffs
open MeasureTheory

variable {d : Shape} {G : Type} [Group G] [Countable G] {P : Dynamics d G}
    {F : Fin d.p → G} {flatG : G → Prop}

theorem OK_meas (D : Coeffs P F flatG) (j : G × Fin d.p) :
    MeasurableSet {x | D.OK j x} := by
  classical
  have tie (a b : G) : Measurable (fun x : P.X => P.tie x.1 a b) :=
    (measurableSet_setOfPred.mp (P.tie_meas a b)).comp measurable_fst
  have valid (A : Finset G) :
      Measurable (fun x : P.X => ∀ a ∈ A, ∀ b ∈ A, P.tie x.1 a b → a = b) := by
    refine Measurable.forall fun a => Measurable.imp measurable_const ?_
    refine Measurable.forall fun b => Measurable.imp measurable_const ?_
    exact (tie a b).imp measurable_const
  have energy (A : Finset G) :
      Measurable (fun x : P.X => ∑ a ∈ A, D.Kraw j x a ^ 2) :=
    A.measurable_fun_sum fun a _ => (D.Kraw_meas j a).pow_const 2
  apply measurableSet_setOfPred.mpr
  unfold OK
  refine Measurable.and ?_ ?_
  · refine Measurable.forall fun a => Measurable.forall fun b => ?_
    exact (tie a b).imp ((D.Kraw_meas j a).eq (D.Kraw_meas j b))
  · refine Measurable.exists fun n => Measurable.forall fun A => ?_
    exact (valid A).imp (measurableSet_setOfPred.mp
      (measurableSet_le (energy A) (measurable_const (a := (n : ℝ)))))

theorem K_meas (D : Coeffs P F flatG) (j : G × Fin d.p) (a : G) :
    Measurable (fun x => D.K j x a) := by
  classical
  exact Measurable.ite (D.OK_meas j) (D.Kraw_meas j a) measurable_const

end HTPair.Coeffs
