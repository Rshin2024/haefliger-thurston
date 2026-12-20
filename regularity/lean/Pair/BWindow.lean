import Pair.VPoint

/-! Transfer arbitrary almost-everywhere statements from the normalized
frequency law to ambient covectors lying in the window. -/
namespace HTPair.B
open MeasureTheory

variable {d : Shape} {G : Type} [Group G]

private theorem point_embedding (P : Dynamics d G) : MeasurableEmbedding P.point := by
  change MeasurableEmbedding (Prod.map (id : P.Y → P.Y) (Subtype.val : Freq d → E d))
  exact MeasurableEmbedding.id.prodMap (MeasurableEmbedding.subtype_coe
    (show MeasurableSet (window d) from measurableSet_closedBall))

private theorem point_measure (P : Dynamics d G) :
    Measure.map P.point (P.μ.prod (law d)) =
      P.measure.restrict (Set.univ ×ˢ window d) := by
  have : SFinite (scaled d) := by unfold scaled; infer_instance
  rw [P.map_point_eq, Dynamics.measure, ← Measure.prod_restrict, Measure.restrict_univ]

private theorem subtype_transfer {Y Z : Type} [MeasurableSpace Y] [MeasurableSpace Z]
    {S : Set Z} {ν : Measure (Y × S)} {μ : Measure (Y × Z)}
    (he : MeasurableEmbedding (Prod.map (id : Y → Y) (Subtype.val : S → Z)))
    (hm : ν.map (Prod.map (id : Y → Y) (Subtype.val : S → Z)) =
      μ.restrict (Set.univ ×ˢ S))
    (p : Y → S → Prop) (hp : ∀ᵐ x ∂ν, p x.1 x.2) :
    ∀ᵐ x ∂μ, ∀ h : x.2 ∈ S, p x.1 ⟨x.2,h⟩ := by
  let q : Y × Z → Prop := fun x => ∀ h : x.2 ∈ S, p x.1 ⟨x.2,h⟩
  have hq : ∀ᵐ x ∂ν.map (Prod.map id Subtype.val), q x := by
    rw [he.ae_map_iff]
    exact hp.mono (fun _ hx _ => hx)
  rw [hm] at hq
  exact (ae_imp_of_ae_restrict hq).mono (fun _ hx h => hx ⟨Set.mem_univ _,h⟩ h)

set_option maxHeartbeats 600000 in
theorem window_ae (P : Dynamics d G) (p : P.Y → Freq d → Prop)
    (hp : ∀ᵐ x ∂P.μ.prod (law d), p x.1 x.2) :
    ∀ᵐ x : P.Y × E d ∂P.measure, ∀ h : x.2 ∈ window d, p x.1 (⟨x.2,h⟩ : Freq d) :=
  subtype_transfer (Y := P.Y) (Z := E d) (S := window d) (ν := P.μ.prod (law d)) (μ := P.measure)
    (point_embedding P) (point_measure P) p hp

end HTPair.B

