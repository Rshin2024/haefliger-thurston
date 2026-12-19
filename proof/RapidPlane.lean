import RapidLayout
import ShiftBounds

/-! The plane instance with rational shifts. -/
noncomputable section
namespace HaefligerThurston.Rapid
open HaefligerThurston.Local HaefligerThurston.Shifts
open HaefligerThurston.Summation HaefligerThurston.Slots
open Filter Metric Set

lemma active_bounded : active ⊆ closedBall (0:Plane) 1 := by
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  rw [mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos hx.1,abs_of_pos hy.1]
  exact max_le hx.2.le hy.2.le

lemma rect_exists : rect.Nonempty :=
  (nonempty_Ioo.mpr a_lt_b).prod (nonempty_Ioo.mpr a_lt_b)

theorem plane_charts {D : Set Plane} {J : Diff Plane}
    (h : MapsTo (act J) D rect) (hd : IsClosed D) (hc : Convex ℝ D) :
    Charts (layout D J) where
  closed := hd
  convex := hc
  bounded := ⟨1,fun i => (slot_active (h.mono_right rect_active) i).trans active_bounded⟩
  disjoint := slot_disjoint_rect h
  derivative := controlled (h.mono_right rect_active)

theorem plane_realize {D : Set Plane} {J : Diff Plane}
    (h : MapsTo (act J) D rect) (hd : IsClosed D) (hc : Convex ℝ D)
    (x : Grid (Diff Plane)) (hx : x ∈ arrays D) :
    ∃ y : ℕ → Diff Plane, Sequences y ∧ ∀ ν, (layout D J).Acts x ν (y ν) := by
  obtain ⟨y,hy,h'⟩ := (plane_charts h hd hc).realize x hx
  exact ⟨y,scale_iff.mp hy,h'⟩

end HaefligerThurston.Rapid
