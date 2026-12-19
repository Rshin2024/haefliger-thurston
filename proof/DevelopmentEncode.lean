import DevelopmentForm
import VerticalRetract

/-! The comparison from reduced chains to normalized orbit chains. -/
noncomputable section
namespace HaefligerThurston.Development
open Smooth Fourier AffinePlot AffinePlot.Sheets
open Refinement Refinement.Tuples Diagram
open scoped Classical Diagram
variable {ι X Y I : Type} [Fintype ι] {n m r : ℕ}

namespace Finite
open Diagram.Bary
open Placement.Linear.Model (gen red)

def encode : (space ι).A →+ Observation ι :=
  Placement.Linear.Model.extend (fun n x => Diagram.trace (form x.val) (simplex (Graph.whole n)))

lemma encode_gen (x : Plot ι n) :
    encode (gen (M:=space ι) x) = Diagram.trace (form x.val) (simplex (Graph.whole n)) :=
  Placement.Linear.Model.extend_gen _ _

lemma vector (x : Plot ι n) (v : Fin (m+1) → Fin (n+1)) :
    encode (gen (M:=space ι) ((space ι).pull x v)) =
    Diagram.trace (form x.val) (simplex (List.ofFn v)) := by
  rw [encode_gen]
  change Diagram.trace (form (x.pull _).val) _ = _
  rw [pull,trace_move,trace_pull,induced_simplex,Graph.whole,Diagram.whole,List.map_ofFn,
    Function.comp_id]

lemma encode_simplex (x : Plot ι n) (v : Raw (Fin (n+1))) :
    encode (Placement.Linear.Model.simplex (M:=space ι) x v) =
      Diagram.trace (form x.val) (q _ v) := by
  apply Placement.Linear.by_words
    (f:=encode.comp (Placement.Linear.Model.simplex (M:=space ι) x))
    (g:=(Diagram.trace (form x.val)).comp (q _))
  · rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,Placement.Linear.Model.simplex,
      Placement.Linear.draw_empty,map_zero]
    exact (map_zero _).symm.trans (congrArg _ (simplex_nil (X:=Fin (n+1))).symm)
  intro k w
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,Placement.Linear.Model.simplex_vector]
  exact vector x w

lemma normalized (z : (space ι).A) :
    encode (_root_.HaefligerThurston.Vertical.project (space ι) z) = encode z := by
  apply Placement.Linear.Model.on_gen (f:=encode.comp (_root_.HaefligerThurston.Vertical.project (space ι)))
  intro n x
  rw [AddMonoidHom.comp_apply,←Placement.Linear.Model.simplex_id x,_root_.HaefligerThurston.Vertical.project_simplex,
    encode_simplex,encode_simplex]
  exact congrArg _ (Grid.indistinguishable _)

lemma boundary (z : (space ι).A) :
    encode ((space ι).d z) = Diagram.face (principal ι) (encode z) := by
  apply Placement.Linear.Model.on_gen (f:=encode.comp (space ι).d)
    (g:=(Diagram.face (principal ι)).comp encode)
  intro n x
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,←Placement.Linear.Model.simplex_id x,
    Placement.Linear.Model.simplex_d,encode_simplex,encode_simplex,face_trace,d_q]

end Finite
end HaefligerThurston.Development
