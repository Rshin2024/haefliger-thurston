import RapidFactors
import RapidPlane
import ShiftCompression

/-! The plane box exists for every specified radius. Only the ordinary
single-element recipe goes into its construction. -/
noncomputable section
namespace HaefligerThurston.Rapid
open HaefligerThurston.Local HaefligerThurston.Shifts
open HaefligerThurston.Summation HaefligerThurston.Slots
open Filter Metric Set

abbrev PlaneGroup := Diff Plane
abbrev PlaneScale := scale Plane
abbrev PlaneBox := Box PlaneScale Plane

theorem plane_box (W : PlaneScale.Splitting) (b : ℕ) :
    ∃ B : PlaneBox, B.small = arrays (closedBall (0:Plane) b) := by
  obtain ⟨R,hR,h⟩ := grid_factors W b
  obtain ⟨J,hj⟩ := compress_rect R
  have p := plane_charts hj isClosed_closedBall (convex_closedBall ..)
  have e : closedBall (0:Plane) b ⊆ (layout (closedBall (0:Plane) R) J).region :=
    closedBall_subset_closedBall (Nat.cast_le.mpr hR)
  exact ⟨p.box e h,rfl⟩

theorem plane_all (r : ℝ) :
    ∃ J : PlaneGroup, ∀ x ∈ arrays (closedBall (0:Plane) r), ∃ y : ℕ → PlaneGroup,
      Sequences y ∧ ∀ ν, (layout (closedBall (0:Plane) r) J).Acts x ν (y ν) := by
  obtain ⟨J,hj⟩ := compress_rect r
  exact ⟨J,plane_realize hj isClosed_closedBall (convex_closedBall ..)⟩

end HaefligerThurston.Rapid
