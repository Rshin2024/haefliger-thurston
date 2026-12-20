import Pair.QExtend

/-! Linear substitution in frequency, with the spatial point fixed. -/
noncomputable section
namespace HTPair
open MeasureTheory Set
open scoped ENNReal
variable {d : Shape} {G : Type} [Group G] {F : Fin d.p → G} {flatG : G → Prop}

namespace Dynamics
variable (P : Dynamics d G)


lemma trans_cov (a : G) (y : P.Y) (ξ : E d) :
    trans (P.A a y) (P.cov a y ξ) = ξ := by
  apply ext_inner_right ℝ
  intro z
  rw [q_trans_inner, cov, q_trans_inner]
  have h : P.A a⁻¹ (P.T a y) * P.A a y = 1 := by
    rw [← P.A_mul, inv_mul_cancel, P.A_one]
  change inner ℝ ξ ((P.A a⁻¹ (P.T a y) * P.A a y) z) = _
  rw [h]
  rfl

lemma cov_subst (a : G) {f : P.X → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, ENNReal.ofReal ((P.J a x.1)⁻¹) * f (x.1, P.cov a x.1 x.2) ∂P.measure) =
      ∫⁻ x, f x ∂P.measure := by
  have hm : Measurable (fun x : P.X => ENNReal.ofReal ((P.J a x.1)⁻¹) *
      f (x.1, P.cov a x.1 x.2)) :=
    (((P.det_meas a).comp measurable_fst).inv.ennreal_ofReal).mul
      (hf.comp (measurable_fst.prodMk (P.cov_meas a)))
  rw [measure, lintegral_prod _ hm.aemeasurable, lintegral_prod _ hf.aemeasurable]
  apply lintegral_congr
  intro y
  let f₀ : E d → ℝ≥0∞ := fun ξ => f (y,ξ)
  have hf₀ : Measurable f₀ := hf.comp measurable_prodMk_left
  have hc := P.cov_cont a y
  change (∫⁻ ξ, ENNReal.ofReal ((P.J a y)⁻¹) * f₀ (P.cov a y ξ) ∂scaled d) =
    ∫⁻ ξ, f₀ ξ ∂scaled d
  rw [lintegral_const_mul _ (show Measurable (fun ξ => f₀ (P.cov a y ξ))
       from hf₀.comp hc.measurable),
    ← lintegral_map hf₀ hc.measurable, P.cov_map, lintegral_smul_measure,
    smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr (P.J_pos a y).le),
    inv_mul_cancel₀ (P.J_pos a y).ne', ENNReal.ofReal_one, one_mul]

end Dynamics
end HTPair
