import FourierGraphColorSlice
/-!
# Signed width and estimates on single colored slices and prisms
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

variable [Nonempty ι] {J : Type} [Fintype J] [Nonempty J]
   (S : Selectors (Ω ι) J) (h : ∀ w∈S.weights, SmoothWeight w)


omit [Nonempty J] in
lemma own_list {l : List (Positions ι n)} (e : valid S.weights (m+1) l)
    (quiet : ∀ y∈l, ∀ w∈l, ∀ x∈W, y x=w x)
    (ready : Ready d A (price h n m)) (u : Good E d A F) :
    Single (E∪W) d (output A (price h n m)) m
      (Diagram.trace ((inclusion (base ι κ)).send ((evaluation ι κ).substitute F))
        (simplex l)) := by
  obtain ⟨v,rfl⟩ := Gauge.list_of_length e.1
  exact ⟨_,u.batch h (valid_fin e) (fun _ hx i j =>
    quiet _ (List.mem_ofFn.mpr ⟨i,rfl⟩) _ (List.mem_ofFn.mpr ⟨j,rfl⟩) _ hx) ready,
    (reindexed _ _).symm⟩

theorem Single.slice (k : n<Fintype.card J) (b i : J)
    (ready : Ready d A (price h n n)) (u : Single E d A n z) :
    Terms (Single (E∪S.region i) d (output A (price h n n)) n)
      (2^n * Selectors.width J n) (pieces S κ b i z) := by
  have g := u.genuine
  obtain ⟨F,w,rfl⟩ := u
  have e : (whole n).length=n+1 := List.length_ofFn
  rw [pieces,Selectors.slice_eq _ _ _ _ _ g,Selectors.push,AddMonoidHom.comp_apply,
    AddMonoidHom.comp_apply,realize,retrieve_trace,Rule.on_trace,Diagram.Morph.pass_trace]
  apply counted (S.controlled_piece i k e) ((Diagram.trace _).comp (q _))
  rintro l ⟨a,f⟩
  exact own_list S h f a ready w

theorem Single.prism (ready : Ready d A (price h n (n+1))) (u : Single E d A n z) :
    Terms (Single E d (output A (price h n (n+1))) (n+1))
      (2^n * Selectors.cost J (n+1)) (path S κ z) := by
  obtain ⟨F,w,rfl⟩ := u
  have e : (whole n).length=n+1 := List.length_ofFn
  rw [path,Selectors.track,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,
    realize,retrieve_trace,Rule.on_trace,Diagram.Morph.pass_trace]
  apply counted (S.controlled_prism e) ((Diagram.trace _).comp (q _))
  intro l a
  have t := own_list (W:=∅) S h a (fun _ _ _ _ _ hx => False.elim hx) ready w
  rwa [Set.union_empty] at t

end Color

end HaefligerThurston.Fourier.Graph
