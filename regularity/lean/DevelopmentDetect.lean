import DevelopmentUnpack

/-! The embedding detects every normalized chain. -/
noncomputable section
namespace HaefligerThurston.Development
open Smooth Fourier AffinePlot AffinePlot.Sheets
open Refinement Refinement.Tuples Diagram
open scoped Classical Diagram
variable {ι X Y I : Type} [Fintype ι] {n m r : ℕ}

namespace Finite
open Diagram.Bary
open Placement.Linear.Model (gen red)

open HaefligerThurston.Vertical

lemma view_raw (x : Plot ι n) (v : Raw (Fin (n+1))) :
    view (form x.val) v = Placement.Linear.Model.simplex (M:=space ι) x v := by
  apply Placement.Linear.by_words
  · rw [view_word,Placement.Linear.Model.simplex,Placement.Linear.draw_empty]
    rfl
  intro k w
  rw [view_word,Diagram.vector,atom,decode_pull,Placement.Linear.Model.simplex_vector]

lemma unpack_encode (z : (space ι).A) :
    unpack (encode z) = project (space ι) z := by
  apply Placement.Linear.Model.on_gen (f:=unpack.comp encode)
  intro n x
  rw [AddMonoidHom.comp_apply,encode_gen,unpack_trace,view_raw,simplex,Grid.raw_q,map_sub,
    Grid.removes_empty (Placement.Linear.Model.simplex (M:=space ι) x)
      (Placement.Linear.draw_empty _),sub_zero]
  exact (project_simplex x (Stairs.ordered n)).symm.trans
    (congrArg (project _) (Placement.Linear.Model.simplex_id x))

theorem detects {z : (space ι).A} (h : project (space ι) z = z) (e : encode z = 0) : z=0 := by
  rw [←h,←unpack_encode,e,map_zero]

end Finite
end HaefligerThurston.Development
