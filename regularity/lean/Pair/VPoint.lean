import Pair.QDefs

/-! # The probability on the frequency window is the corresponding restriction -/

namespace HTPair
open MeasureTheory

lemma law_map_scaled (d : Shape) :
    (law d).map Subtype.val = (scaled d).restrict (window d) := by
  rw [law_map, scaled, Measure.restrict_smul]

namespace Dynamics

variable {d : Shape} {G : Type} [Group G] (P : Dynamics d G)

theorem point_meas : Measurable P.point :=
  measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd)

theorem map_point_eq :
    Measure.map P.point (P.μ.prod (law d)) =
      P.μ.prod ((scaled d).restrict (window d)) := by
  change Measure.map (Prod.map id (Subtype.val : Freq d → E d)) (P.μ.prod (law d)) = _
  rw [← Measure.map_prod_map P.μ (law d) measurable_id measurable_subtype_coe,
    Measure.map_id, law_map_scaled]

lemma point_le : Measure.map P.point (P.μ.prod (law d)) ≤ P.measure := by
  rw [P.map_point_eq, measure]
  have : SFinite (scaled d) := by unfold scaled; infer_instance
  exact Measure.prod_mono le_rfl Measure.restrict_le_self

end Dynamics
end HTPair
