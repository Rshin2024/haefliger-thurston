import Pair.QMap

/-! # The determinant factor and the frequency substitution cancel -/
noncomputable section
namespace HTPair
open MeasureTheory Set
open scoped ENNReal
variable {d : Shape} {G : Type} [Group G] {F : Fin d.p → G} {flatG : G → Prop}

namespace Dynamics
variable (P : Dynamics d G)

instance sigma : SigmaFinite P.measure := by unfold measure; infer_instance

lemma lift_meas (g : G) : Measurable (P.lift g) :=
  ((P.T_meas g).comp measurable_fst).prodMk (P.cov_meas g)

lemma lift_one (z : P.X) : P.lift 1 z = z := by
  simp [lift, P.T_one, P.cov_one]

lemma lift_mul (g h : G) (z : P.X) : P.lift (g*h) z = P.lift g (P.lift h z) := by
  simp only [lift, P.T_mul, P.cov_mul]

lemma lift_preserve (g : G) : MeasurePreserving (P.lift g) P.measure P.measure := by
  refine ⟨P.lift_meas g, ?_⟩
  ext s hs
  rw [Measure.map_apply (P.lift_meas g) hs, measure, Measure.prod_apply ((P.lift_meas g) hs),
    Measure.prod_apply hs]
  let f (y : P.Y) := scaled d (Prod.mk y ⁻¹' s)
  have hf : Measurable f := measurable_measure_prodMk_left hs
  refine Eq.trans ?_ (P.change g f hf)
  apply lintegral_congr
  intro y
  change scaled d (P.cov g y ⁻¹' (Prod.mk (P.T g y) ⁻¹' s)) = ENNReal.ofReal (P.J g y) * _
  rw [← Measure.map_apply (P.cov_cont g y).measurable (measurable_prodMk_left hs),
    P.cov_map, Measure.smul_apply, smul_eq_mul]

lemma lift_tie {z : P.X} {a b : G} (e : P.tie z.1 a b) : P.lift a z = P.lift b z := by
  have inv_id (g : G) :
      P.A g⁻¹ (P.T g z.1) * P.A g z.1 = 1 := by
    rw [← P.A_mul,inv_mul_cancel,P.A_one]
  have right : P.A b z.1 * P.A b⁻¹ (P.T b z.1) = 1 := by
    have eh : P.T b⁻¹ (P.T b z.1) = z.1 := by rw [← P.T_mul,inv_mul_cancel,P.T_one]
    rw [← show P.A b (P.T b⁻¹ (P.T b z.1)) = P.A b z.1 from congrArg (P.A b) eh,
      ← P.A_mul, mul_inv_cancel, P.A_one]
  have ii : P.A a⁻¹ (P.T a z.1) = P.A b⁻¹ (P.T b z.1) := by
    have hh := inv_id a
    rw [P.tie_A e] at hh
    exact left_inv_eq_right_inv hh right
  exact Prod.ext (P.tie_T e) (congrArg (fun A => trans A z.2) ii)

def space : HTOrbit.V.Space G where
  X := P.X
  μ := P.measure
  T := P.lift
  T_one := P.lift_one
  T_mul := P.lift_mul
  preserve := P.lift_preserve
  tie z := P.tie z.1
  tie_meas a b := measurable_fst (P.tie_meas a b)
  tie_equiv z := P.tie_equiv z.1
  tie_left z := P.tie_left z.1
  tie_shift z := P.tie_shift z.1
  tie_T := fun {_ _ _} h => P.lift_tie h

end Dynamics
end HTPair
