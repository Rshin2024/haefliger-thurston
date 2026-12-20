import FourierGraphColorRetain
/-!
# Positive order estimates on all vertical faces in every color simultaneously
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

lemma plots_pull (F : Palette ι κ (Fin (n+1))) (u : Fin (m+1)→Fin (n+1)) (i : κ) :
    plots (F.pull u) i = plots F i ∘ bary (corner ∘ u) :=
  sample_map (get F i) id u

structure Enough (d : ℝ) (A : ℕ→ℝ) : Prop where
  nn : ∀ r, 0≤A r
  pos : 0≤d
  small : d≤1
  low : d*A 1≤1/2

lemma Good.pull (e : Enough d A) (u : Fin (m+1)→Fin (n+1)) (h : Good E d A F) :
    Good E d (faceCost A m) (F.pull u) := by
  constructor
  · intro i;rw [plots_pull]
    exact (h.small _).pull e.nn e.pos e.small e.low _
  · intro i j;rw [plots_pull,plots_pull];exact (h.same i j).pull _

lemma Related.pull (e : Enough d A) (u : Fin (m+1)→Fin (n+1)) (h : Related E V d A F H) :
    Related E V d (faceCost A m) (F.pull u) (H.pull u) := by
  refine ⟨h.left.pull e u,h.right.pull e u,fun i => ?_⟩
  rw [plots_pull,plots_pull];exact (h.close _).pull _

lemma realize_pull {F : Palette ι κ X} (u : Fin (m+1)→X) :
    realize (F.pull u) =
      Diagram.trace ((inclusion (base ι κ)).send F) (simplex (List.ofFn u)) := by
  change Diagram.trace (((inclusion (base ι κ)).send F).pull u) _ = _
  rw [Diagram.trace_pull,induced_simplex,whole,Diagram.whole,List.map_ofFn,Function.comp_id]

lemma whole_degree (k : ℕ) : atom Set.univ k (simplex (Graph.whole k)) :=
  ⟨_,List.length_ofFn,fun _ _ => trivial,rfl⟩

lemma Single.face (e : Enough d A) (h : Single E d A (m+1) z) :
    Terms (Single E d (faceCost A m) m) (m+2) (Diagram.face (base ι κ) z) := by
  obtain ⟨F,u,rfl⟩ := h
  rw [realize,Diagram.face_trace]
  apply (d_limited (whole_degree (m+1))).change
  rintro _ ⟨v,hv,_,rfl⟩
  obtain ⟨v,rfl⟩ := Gauge.list_of_length hv
  exact ⟨_,u.pull e v,(realize_pull v).symm⟩

lemma Marked.face (e : Enough d A) (h : Marked E V d A (m+1) z) :
    Terms (Marked E V d (faceCost A m) m) (m+2) (Diagram.face (base ι κ) z) := by
  obtain ⟨F,H,u,rfl⟩ := h
  rw [difference_eq,map_sub,realize,realize,Diagram.face_trace,Diagram.face_trace]
  apply (d_limited (whole_degree (m+1))).change (mark (base ι κ) F H)
  rintro _ ⟨v,hv,_,rfl⟩
  obtain ⟨v,rfl⟩ := Gauge.list_of_length hv
  refine ⟨_,_,u.pull e v,?_⟩
  rw [difference_eq,realize_pull,realize_pull]
  rfl

end Color

end HaefligerThurston.Fourier.Graph
