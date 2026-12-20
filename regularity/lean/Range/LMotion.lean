import Range.LMotionStep
import Range.LFamily

/-! # Realizing the motion of a compact chart on its entire initial image -/
noncomputable section
namespace HTRange

open FiniteTransport
variable {n r k : ℕ} {U V : Set (E n)}

/-- A based family supported in a compact subset of V realizes the moving chart
on the initial image of U. The spatial order is unchanged. -/
theorem ChartOn.motion (F : ChartOn r (Δ k) U) (hr : 1 ≤ r)
    (hU : IsCompact U) (hV : IsOpen V) (into : ∀ t, Set.MapsTo (F.f t) U V) :
    ∃ A : XObj n r V k, ∀ t x, x ∈ U →
      A.val.val t (F.f (Critical.Component.origin k) x) = F.f t x := by
  obtain ⟨G,hG,hleft⟩ := F.left_family hr hU
  exact Local.motion_of_left F hr hU hV into hG hleft

end HTRange

