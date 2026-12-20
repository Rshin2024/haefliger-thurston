import Orbit.QDefs
import Orbit.VBase
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Reciprocal height cancels the spatial Jacobian exactly. -/
noncomputable section
namespace HTOrbit
open MeasureTheory Set
open scoped ENNReal
variable {d : Shape} {G : Type} [Group G] {F : Fin d.p → G} {flatG : G → Prop}

namespace Profile
variable (P : Profile d G F flatG)

instance sigma : SigmaFinite P.measure := by unfold measure; infer_instance

lemma lift_meas (g : G) : Measurable (P.lift g) :=
  ((P.T_meas g).comp measurable_fst).prodMk
    (measurable_snd.div ((P.det_meas g).comp measurable_fst))

lemma lift_one (z : P.X) : P.lift 1 z = z := by
  simp [lift, P.T_one, P.A_one, show (1 : Matrix d).det = 1 from LinearMap.det_id]

lemma lift_mul (g h : G) (z : P.X) : P.lift (g*h) z = P.lift g (P.lift h z) := by
  have det (a b : Matrix d) : (a*b).det = a.det*b.det := LinearMap.det_comp _ _
  simp only [lift, P.T_mul, P.A_mul, det, div_div, mul_comm]

lemma div_measure {a : ℝ} (ha : 0 < a) {s : Set ℝ} (hs : MeasurableSet s) :
    volume.restrict (Ioi 0) ((fun t => t / a) ⁻¹' s) =
      ENNReal.ofReal a * volume.restrict (Ioi 0) s := by
  have h : Measurable (fun t : ℝ => t/a) := measurable_id.div_const _
  have hm : Measure.map (fun t : ℝ => t/a) volume = ENNReal.ofReal a • volume := by
    simpa only [smul_eq_mul, div_eq_mul_inv, mul_comm, Module.finrank_self, pow_one, inv_inv,
      abs_of_pos ha] using Measure.map_addHaar_smul (volume : Measure ℝ) (inv_ne_zero ha.ne')
  have he : (fun t : ℝ => t/a) ⁻¹' Ioi 0 = Ioi 0 := by
    ext x
    simp [div_pos_iff_of_pos_right ha]
  rw [Measure.restrict_apply (h hs), Measure.restrict_apply hs,
    show volume ((fun t : ℝ => t/a) ⁻¹' s ∩ Ioi 0) =
      Measure.map (fun t : ℝ => t/a) volume (s ∩ Ioi 0) from by
        rw [Measure.map_apply h (hs.inter measurableSet_Ioi), preimage_inter, he]]
  rw [hm,Measure.smul_apply, smul_eq_mul]

lemma lift_preserve (g : G) : MeasurePreserving (P.lift g) P.measure P.measure := by
  refine ⟨P.lift_meas g, ?_⟩
  ext s hs
  rw [Measure.map_apply (P.lift_meas g) hs, measure, Measure.prod_apply ((P.lift_meas g) hs),
    Measure.prod_apply hs]
  let v : Measure ℝ := volume.restrict (Ioi 0)
  let f (y : P.Y) := v (Prod.mk y ⁻¹' s)
  have hf : Measurable f := measurable_measure_prodMk_left hs
  refine Eq.trans ?_ (P.change g f hf)
  apply lintegral_congr
  intro y
  exact div_measure (s := Prod.mk (P.T g y) ⁻¹' s) (P.A_pos g y) (measurable_prodMk_left hs)

def space : V.Space G where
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
  tie_T := by
    intro x a b e
    simp only [lift, P.tie_T e, P.tie_A e]

end Profile
end HTOrbit
