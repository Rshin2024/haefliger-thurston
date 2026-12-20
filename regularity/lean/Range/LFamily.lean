import Range.LFamilyAnchor
import Range.LFamilyGlue
import Range.LInverse

/-! # Left inverses varying continuously in the spatial jets

Correct the inverse near each reference parameter using a small ambient
diffeomorphism. Then combine the resulting inverses on a finite cover.
The weighted sum agrees with each contributing inverse on the chart image,
so one open source neighborhood works for every parameter.
-/

namespace HTRange
open FiniteTransport Critical.Component

variable {n r : ℕ} {K : Set (E n)} {T : Type} [MetricSpace T] [CompactSpace T]

theorem ChartOn.left_family_near (F : ChartOn r T K) (hr : 1 ≤ r) (hK : IsCompact K) :
    ∃ (G : T → E n → E n) (U : Set (E n)), Jets r G ∧ IsOpen U ∧ K ⊆ U ∧
      ∀ t x, x ∈ U → G t (F.f t x) = x := by
  apply Local.glue_left F
  intro a
  obtain ⟨G,U,hG,ho,hk,hleft,_⟩ := F.left hr hK a
  exact Local.anchor_left F hr hK a hG ho hk hleft

theorem ChartOn.left_family (F : ChartOn r T K) (hr : 1 ≤ r) (hK : IsCompact K) :
    ∃ G : T → E n → E n, Jets r G ∧ ∀ t x, x ∈ K → G t (F.f t x) = x := by
  obtain ⟨G,_,hg,_,hk,he⟩ := F.left_family_near hr hK
  exact ⟨G,hg,fun t x hx => he t x (hk hx)⟩

end HTRange
