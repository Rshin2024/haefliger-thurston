import FourierGraphQuiet
import GridPairs
import GridActual
/-!
# Pairwise transfer on the actual normalized chain group
-/
noncomputable section
namespace HaefligerThurston.Fourier.Graph
open Smooth AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff

variable {ι : Type} [Fintype ι]

open AffinePlot Rapid
variable {X Y : Type} {n m k j r : ℕ} {d c ε : ℝ} {A B C : ℕ→ℝ}
  {p : Point n→Actual ι} {g : Point n→Lifts ι}
  {γ : Point m→Ω ι→Point n}

open Diagram.Grid HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples

variable {E V : Set (Ω ι)} {F H : Model ι (Fin (n+1))}
  {s : List (Knob ι)} {v : Fin (m+1)→Positions ι n}

abbrev Chains (ι : Type) [Fintype ι] := Diagram.Orbit (act ι)
abbrev whole (n : ℕ) := Diagram.whole (n+1)

structure Good (E : Set (Ω ι)) (d : ℝ) (A : ℕ→ℝ)
    (F H : Model ι (Fin (n+1))) : Prop where
  left : Smooth d A (normalizeAt (sample F id))
  right : Smooth d A (normalizeAt (sample H id))
  same : Same E (sample F id) (sample H id)

def Marked (E : Set (Ω ι)) (d : ℝ) (A : ℕ→ℝ) (n : ℕ) (z : Chains ι) :=
  ∃ F H : Model ι (Fin (n+1)), Good E d A F H ∧ z=mark (act ι) F H (simplex (whole n))

lemma mark_pull {F H : Model ι X} (v : Fin (m+1)→X) :
    mark (act ι) (F.pull v) (H.pull v) (simplex (whole m)) =
      mark (act ι) F H (simplex (List.ofFn v)) := by
  have e (F : Model ι X) : (inclusion (act ι)).send (F.pull v) =
      ((inclusion (act ι)).send F).pull v := rfl
  rw [mark,mark,AddMonoidHom.sub_apply,AddMonoidHom.sub_apply,e,e,
    Diagram.trace_pull,Diagram.trace_pull,induced_simplex,whole,Diagram.whole,List.map_ofFn,
    Function.comp_id]

variable [Nonempty ι] (h : ∀ w∈s, SmoothWeight w) (u : Good E d A F H)
  (ready : Ready d A (price h n m))

include u ready in
theorem on_tree (e : ∀ i, v i∈trees _ s)
    (quiet : ∀ x∈V, ∀ i j, v i x=v j x) :
    Marked (E∪V) d (output A (price h n m)) m
      (mark (act ι) ((evaluation ι).substitute F) ((evaluation ι).substitute H)
        (simplex (List.ofFn v))) := by
  have a := Graph.apply h e u.left ready
  have b := Graph.apply h e u.right ready
  have c := preserve a b u.same quiet
  rw [←mark_pull]
  exact ⟨_,_,⟨a.smooth,b.smooth,c⟩,rfl⟩

include u ready in
theorem on_image {z : Chains ι} {L : List (Positions ι n)}
    (e : valid s (m+1) L)
    (quiet : ∀ y∈L, ∀ w∈L, ∀ x∈V, y x=w x)
    (eq : z = mark (act ι) ((evaluation ι).substitute F) ((evaluation ι).substitute H)
      (simplex L)) :
    Marked (E∪V) d (output A (price h n m)) m z := by
  obtain ⟨v,hv⟩ := Gauge.list_of_length e.1
  subst L;subst z
  exact on_tree h u ready (valid_fin e) (fun x hx i j =>
    quiet _ (List.mem_ofFn.mpr ⟨i,rfl⟩) _ (List.mem_ofFn.mpr ⟨j,rfl⟩) _ hx)

end HaefligerThurston.Fourier.Graph
