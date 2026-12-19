import FourierGraphColorControl
/-!
# Common graph selectors applied to every color of the same term
-/
noncomputable section
namespace HaefligerThurston.Fourier.Graph
open HaefligerThurston.Smooth AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff

variable {ι : Type} [Fintype ι]

open AffinePlot Rapid
variable {X Y : Type} {n m k j r : ℕ} {d c ε : ℝ} {A B C : ℕ→ℝ}
  {p : Point n→Actual ι} {g : Point n→Lifts ι}
  {γ : Point m→Ω ι→Point n}

namespace Color
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Diagram.Grid
open scoped Diagram Classical
variable {κ κ' : Type} {E V W : Set (Ω ι)}

variable {z : Cycle ι κ} {F H : Palette ι κ (Fin (n+1))}


def evaluation (ι κ : Type) [Fintype ι] : Evaluation (Ω ι) (κ→Actual ι) where
  eval u i := Graph.eval (fun x => u x i)
  same _ := funext (fun _ => Graph.constant _)
  moves _ _ := funext (fun _ => Graph.right _ _)

def batch (F : Palette ι κ (Fin (n+1))) (v : Fin (m+1)→Positions ι n) :=
  ((evaluation ι κ).substitute F).pull v

lemma batch_value (F : Palette ι κ (Fin (n+1))) (v : Fin (m+1)→Positions ι n) (i : κ) :
    plots (batch F v) i = sample ((actual ι).substitute (get F i)) v := rfl

lemma reindexed (F : Palette ι κ (Fin (n+1))) (v : Fin (m+1)→Positions ι n) :
    realize (batch F v) =
      Diagram.trace ((inclusion (base ι κ)).send ((evaluation ι κ).substitute F)) (simplex (List.ofFn v)) :=
  realize_pull _

variable [Nonempty ι] {v : Fin (m+1)→Positions ι n}
    {s : List (Knob ι)} (h : ∀ w∈s, SmoothWeight w)
    (hv : ∀ i, v i∈trees _ s)
    (quiet : ∀ x∈W, ∀ i j, v i x=v j x)
    (ready : Ready d A (price h n m))
include hv ready

lemma Good.applied (u : Good E d A F) (i : κ) :
    Applied d (output A (price h n m)) (get F i) v :=
  Graph.apply h hv (u.small i) ready

include quiet

theorem Good.batch (u : Good E d A F) :
    Good (E∪W) d (output A (price h n m)) (Color.batch F v) := by
  have a := u.applied h hv ready
  exact ⟨fun i => (a i).smooth,
    fun i j => preserve (f:=id) (v:=v) (a i) (a j) (u.same i j) quiet⟩

theorem Related.batch (u : Related E V d A F H) :
    Related (E∪W) (V∪W) d (output A (price h n m)) (Color.batch F v) (Color.batch H v) :=
  ⟨u.left.batch h hv quiet ready,u.right.batch h hv quiet ready,
    fun i => preserve (f:=id) (v:=v) (u.left.applied h hv ready i)
      (u.right.applied h hv ready i) (u.close i) quiet⟩

theorem on_image (u : Related E V d A F H)
    (w : z=mark (base ι κ) ((evaluation ι κ).substitute F) ((evaluation ι κ).substitute H)
      (simplex (List.ofFn v))) :
    Marked (E∪W) (V∪W) d (output A (price h n m)) m z := by
  refine ⟨_,_,u.batch h hv quiet ready,?_⟩
  rw [difference_eq,reindexed,reindexed,w];rfl

end Color

end HaefligerThurston.Fourier.Graph
