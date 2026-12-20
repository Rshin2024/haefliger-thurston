import DevelopmentDecode

/-! Read a normalized orbit chain using the natural signed section. -/
noncomputable section
namespace HaefligerThurston.Development
open Smooth Fourier AffinePlot AffinePlot.Sheets
open Refinement Refinement.Tuples Diagram
open scoped Classical Diagram
variable {ι X Y I : Type} [Fintype ι] {n m r : ℕ}

namespace Finite
open Diagram.Bary
open Placement.Linear.Model (gen red)

def view (F : Family (principal ι) X) : Raw X →+ (space ι).A :=
  FreeAbelianGroup.lift (fun l => atom (Diagram.label F l))

lemma view_word (F : Family (principal ι) X) (l : List X) :
    view F (word l) = atom (Diagram.label F l) := FreeAbelianGroup.lift_apply_of _ _

lemma view_map (F : Family (principal ι) Y) (f : X→Y) (v : Raw X) :
    view (F.pull f) v = view F (reindex f v) := by
  induction v using FreeAbelianGroup.induction_on with
  | zero => simp
  | neg _ ih => simp only [map_neg,ih]
  | add _ _ ih ik => simp only [map_add,ih,ik]
  | of l =>
    change view _ (word l) = view _ (reindex _ (word l))
    rw [view_word,reindex_word,view_word,Diagram.label_map]

lemma view_move (F : Family (principal ι) X) (u : Equiv.Perm (Space ι)) (v : Raw X) :
    view (F.move u) v = view F v := by
  induction v using FreeAbelianGroup.induction_on with
  | zero => simp
  | neg _ ih => simp only [map_neg,ih]
  | add _ _ ih ik => simp only [map_add,ih,ik]
  | of l =>
    change view _ (word l) = view _ (word l)
    rw [view_word,view_word]
    exact atom_move (F.pull l.get) _

def read (ι : Type) [Fintype ι] :
    Diagram.Recipe (principal ι) ((space ι).A) where
  run F := (view F).comp (Grid.raw _)
  nat F f z := by rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,view_map,Grid.raw_maps]

lemma read_draw (F : Family (principal ι) X) (x : Normal X) :
    (read ι).map (Diagram.draw F x) = view F (Grid.raw X x) := (read ι).on_draw _ _

lemma read_move (g : Equiv.Perm (Space ι)) (x : Diagram.Chains (principal ι)) :
    (read ι).map (x * Diagram.vertex _ g) = (read ι).map x := by
  induction x using Diagram.induction with
  | zero => rw [zero_mul]
  | neg _ ih => simp only [neg_mul,map_neg,ih]
  | add _ _ ih ik => simp only [add_mul,map_add,ih,ik]
  | init n F => rw [Diagram.move_draw,read_draw,read_draw,view_move]

def unpack : Observation ι →+ (space ι).A :=
  Diagram.descend (read ι).map read_move

lemma unpack_trace (F : Family (principal ι) X) (v : Normal X) :
    unpack (Diagram.trace F v) = view F (Grid.raw X v) := read_draw _ _

end Finite
end HaefligerThurston.Development
