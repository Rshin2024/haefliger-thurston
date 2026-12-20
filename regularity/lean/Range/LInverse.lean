import Range.GNear
import Range.LInverseCut

/-! # A global left inverse near the compact carrier of any one chart -/
noncomputable section
namespace HTRange

open FiniteTransport

variable {n r : ℕ} {K : Set (E n)}

/-- Fixing a parameter, the inverse extends globally while retaining
the prescribed regularity and the left inverse law near the carrier. -/
theorem ChartOn.left {T : Type} [TopologicalSpace T] [CompactSpace T]
    (F : ChartOn r T K) (hr : 1 ≤ r) (hK : IsCompact K) (t : T) :
    ∃ (G : E n → E n) (U : Set (E n)), ContDiff ℝ r G ∧ IsOpen U ∧ K ⊆ U ∧
      (∀ x ∈ U, G (F.f t x) = x) ∧ IsOpen (F.f t '' U) := by
  obtain ⟨U,hU,hsub,hi,hu⟩ := F.near hr hK
  exact left_of_injective_on (F.f t) (F.jets.regular t) hr hK hU hsub (hi t) (hu t)

end HTRange
