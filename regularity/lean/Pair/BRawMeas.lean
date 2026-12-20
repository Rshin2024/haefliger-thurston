import Pair.QMatrix

/-! Measurability of the raw coefficient after zero extension at the window. -/
noncomputable section
namespace HTPair.Coeffs
open MeasureTheory

variable {d : Shape} {G : Type} [Group G] {P : Dynamics d G}
    {F : Fin d.p → G} {flatG : G → Prop}

theorem Kraw_meas (D : Coeffs P F flatG) (j : G × Fin d.p) (a : G) :
    Measurable (fun x => D.Kraw j x a) := by
  classical
  let S : Set P.X := {x | P.cov a x.1 x.2 ∈ window d}
  have hs : MeasurableSet S := (P.cov_meas a) measurableSet_closedBall
  let q : S → Freq d := fun x => ⟨P.cov a x.val.1 x.val.2, x.property⟩
  have hq : Measurable q := ((P.cov_meas a).comp measurable_subtype_coe).subtype_mk
  have hy : Measurable (fun x : S => x.val.1) := measurable_fst.comp measurable_subtype_coe
  have hv : Measurable (fun x : S => D.V j.1 j.2 x.val.1 a (q x)) :=
    (D.V_meas j.1 j.2 a).comp (hy.prodMk hq)
  have hc : Continuous (density d) := continuous_const.add (continuous_norm.pow d.d)
  have hd : Measurable (fun x : S => density d x.val.2) :=
    hc.measurable.comp (measurable_snd.comp measurable_subtype_coe)
  have hj : Measurable (fun x : S => Real.sqrt (P.J a x.val.1)) :=
    Real.continuous_sqrt.measurable.comp ((P.det_meas a).comp hy)
  exact Measurable.dite (s := S) ((hd.div hj).mul hv)
    (measurable_const (a := (0 : ℝ))) hs

end HTPair.Coeffs
