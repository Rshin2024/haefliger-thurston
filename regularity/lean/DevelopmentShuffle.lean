import DevelopmentDetect
import FourierVerticalPreserve
import FullSlotStageNormalized
import ReceiptEdgeSum

/-! The signed integral action has one term for each ordinary
shuffle before normalization. Every summand respects the exterior
and selected markings separately. -/
noncomputable section
namespace HaefligerThurston.Development.Shift
open Smooth Fourier AffinePlot
open Refinement Refinement.Tuples
open Fourier.Vertical
open scoped Classical Diagram
open Placement.Linear.Model
open Development.Finite (space)
variable {ι I J : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {X Y : Stage ι I} {Z : Stage ι J} {n m r : ℕ}
    {a : ThinArray.Weight I} (u : Actor a X Y r)

abbrev Grid (r n : ℕ) := Fin (r+1) × Fin (n+1)
abbrev path (r n m : ℕ) := Fin (m+1) → Grid r n

def steps (r n : ℕ) := Tuples.shuffle (Graph.whole r) (Graph.whole n)

lemma steps_mem (r n : ℕ) : steps r n ∈ Placement.Linear.level _ (r+n) := by
  apply map_words (f:=AddMonoidHom.id _) _ (shuffle_words _ _)
  intro l h
  apply word_mem
  have e := h.length
  simp only [Graph.whole,Diagram.whole,List.length_ofFn] at e
  omega

def act (x : X.Entry a n) (v : path r n m) : Y.Entry a m :=
  u.act x (corner ∘ (Prod.fst ∘ v)) (corner ∘ (Prod.snd ∘ v))

def signed (x : X.Entry a n) (v : path r n m) : Y.chains a :=
  _root_.HaefligerThurston.Vertical.project (Y.modelOf a) (gen (M:=Y.modelOf a) (act u x v))

def input (x : X.Entry a n) := Placement.Linear.draw (fun _ v => signed u x v)
def combined : X.chains a →+ Y.chains a := extend (fun n x => input u x (steps r n))

lemma combined_gen (x : X.Entry a n) :
    combined u (gen (M:=X.modelOf a) x) = input u x (steps r n) := extend_gen _ _

lemma difference (x y : X.Entry a n) (v : Raw (Grid r n)) :
    input u x v - input u y v = Placement.Linear.draw (fun _ l => signed u x l - signed u y l) v := by
  apply Placement.Linear.by_words (f:=input u x - input u y)
  · simp only [input,AddMonoidHom.sub_apply,Placement.Linear.draw_empty,sub_zero]
  intro k w
  simp only [input,AddMonoidHom.sub_apply,Placement.Linear.draw_vector]

end HaefligerThurston.Development.Shift
