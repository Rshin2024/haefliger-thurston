import Pair.QAction
import Pair.VPoint

/-! # Extending observables from the window and changing frequency -/
noncomputable section
namespace HTPair
open MeasureTheory Set
open scoped ENNReal
variable {d : Shape} {G : Type} [Group G] {F : Fin d.p → G} {flatG : G → Prop}

namespace Dynamics
variable (P : Dynamics d G)

open scoped Classical in
def extend (f : P.Y × Freq d → ℝ≥0∞) (x : P.X) : ℝ≥0∞ :=
  if h : x.2 ∈ window d then f (x.1,⟨x.2,h⟩) else 0

lemma extend_meas {f : P.Y × Freq d → ℝ≥0∞} (hf : Measurable f) :
    Measurable (P.extend f) := by
  classical
  let S : Set P.X := {x | x.2 ∈ window d}
  have hs : MeasurableSet S := measurable_snd measurableSet_closedBall
  let u : S → Freq d := fun x => ⟨x.val.2,x.property⟩
  have hu : Measurable u := (measurable_snd.comp measurable_subtype_coe).subtype_mk
  have hy : Measurable (fun x : S => x.val.1) := measurable_fst.comp measurable_subtype_coe
  exact Measurable.dite (s := S) (hf.comp (hy.prodMk hu)) measurable_const hs

lemma extend_integral {f : P.Y × Freq d → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, P.extend f x ∂P.measure) = ∫⁻ z, f z ∂P.μ.prod (law d) := by
  classical
  have eq : Measure.map P.point (P.μ.prod (law d)) =
      P.measure.restrict (univ ×ˢ window d) := by
    rw [P.map_point_eq,measure,← Measure.prod_restrict,Measure.restrict_univ]
  have hh : (∫⁻ x in univ ×ˢ window d, P.extend f x ∂P.measure) =
      ∫⁻ z, f z ∂P.μ.prod (law d) := by
    rw [← eq, lintegral_map (P.extend_meas hf) P.point_meas]
    apply lintegral_congr
    intro z
    simp [point, extend, z.2.property]
  refine Eq.trans ?_ hh
  rw [← lintegral_indicator (MeasurableSet.univ.prod measurableSet_closedBall)]
  apply lintegral_congr
  intro z
  by_cases h : z.2 ∈ window d
  · exact (indicator_of_mem (show z ∈ univ ×ˢ window d from ⟨mem_univ _,h⟩) _).symm
  · rw [indicator_of_notMem (show z ∉ univ ×ˢ window d from fun v => h v.2)]
    simp [extend,h]

end Dynamics
end HTPair
