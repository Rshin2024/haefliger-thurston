import FullSlotDevelopFace

/-!
# The canonical single-slot reading respects the genuine diagram boundary
-/

noncomputable section
namespace HaefligerThurston.Fourier.Slot.Develop
open Filter Real Smooth AffinePlot AffinePlot.Sheets
open scoped Classical Topology ContDiff RealInnerProductSpace
open Graph Graph.Color
open Refinement.Tuples
open Placement.Linear.Model (gen simplex_d simplex_id simplex_vector d_vertex)
open FiniteSlot (Valid)
open Diagram.Grid (inclusion)
open scoped Diagram

variable {ι : Type} [Fintype ι] {n m : ℕ}
  {a : ι → ℝ} {L : Space ι ≃L[ℝ] Space ι} {P : Sheets.Paint ι n}

abbrev localModel (ι : Type) [Fintype ι] := FiniteSlot.model (Space ι)

def present (P : Sheets.Paint ι n) (u : Normal (Fin (n+1))) :=
  Diagram.trace ((inclusion (base ι (Set ι))).send P) u

lemma view_vector (h : Eligible a L P) (v : Fin (m+1) → Fin (n+1)) :
    raw a L (Source.view P (word (List.ofFn v))) =
      gen (M:=localModel ι) ((localModel ι).pull (decode a L P) v) := by
  rw [Source.view_word,Diagram.vector,Source.atom,raw_of,Source.center,move,pull h]

lemma raw_view (h : Eligible a L P) (z : Raw (Fin (n+1))) :
    raw a L (Source.view P z) =
      Placement.Linear.Model.simplex (M:=localModel ι) (decode a L P) z := by
  apply Placement.Linear.by_words (f:=(raw a L).comp (Source.view P))
  · rw [AddMonoidHom.comp_apply,Source.view_word,show Source.atom (Diagram.label P []) = 0 from rfl,map_zero,
      Placement.Linear.Model.simplex,Placement.Linear.draw_empty]
  intro k v
  rw [AddMonoidHom.comp_apply,view_vector h,simplex_vector]

lemma read_present (h : Eligible a L P) (z : Normal (Fin (n+1))) :
    read a L (present P z) =
    _root_.HaefligerThurston.Vertical.project (localModel ι)
      (Placement.Linear.Model.simplex (M:=localModel ι) (decode a L P)
        (Diagram.Grid.raw _ z)) := by
  rw [read,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,present,Source.unpack_trace,raw_view h]

theorem read_realize (h : Eligible a L P) :
    read a L (Color.realize P) =
      _root_.HaefligerThurston.Vertical.project (localModel ι) (gen (M:=localModel ι) (decode a L P)) := by
  change read a L (present P (simplex (Graph.whole n))) = _
  rw [read_present h,simplex,Diagram.Grid.raw_q,map_sub,
    Diagram.Grid.removes_empty (Placement.Linear.Model.simplex (M:=localModel ι) (decode a L P)) (Placement.Linear.draw_empty _),sub_zero]
  have e : Diagram.Grid.normalize _ (word (Graph.whole n)) =
      _root_.HaefligerThurston.Vertical.projection _ (Stairs.ordered n) := rfl
  rw [e,← _root_.HaefligerThurston.Vertical.project_simplex,simplex_id,
    _root_.HaefligerThurston.Vertical.idem]

theorem read_face (h : Eligible a L P) (z : Normal (Fin (n+1))) :
    read a L (Diagram.face (base ι (Set ι)) (present P z)) =
    (localModel ι).d (read a L (present P z)) := by
  unfold present
  rw [Diagram.face_trace]
  change read a L (present P (d _ z)) = (localModel ι).d (read a L (present P z))
  rw [read_present h,read_present h,
    _root_.HaefligerThurston.Vertical.commute,simplex_d,
    Diagram.Grid.commute (Placement.Linear.Model.simplex (M:=localModel ι) (decode a L P)) (Placement.Linear.draw_empty _)]

end HaefligerThurston.Fourier.Slot.Develop
