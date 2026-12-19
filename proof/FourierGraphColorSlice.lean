import FourierGraphColorGrid
/-!
# One list for all sheets in a marked slice and in the prism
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


lemma injective (ι κ : Type) [Fintype ι] : Function.Injective (base ι κ) :=
  fun _ _ h => funext (fun i => Graph.injective ι (congrFun h i))

variable {J : Type} [Fintype J] [Nonempty J] (S : Selectors (Ω ι) J)

abbrev pieces (κ : Type) (b i : J) :=
  S.slice (evaluation ι κ) (injective ι κ) b i

abbrev path (κ : Type) := S.track (evaluation ι κ) (injective ι κ)

variable [Nonempty ι] (h : ∀ w∈S.weights, SmoothWeight w)

omit [Nonempty J] in
lemma image_list {l : List (Positions ι n)} (e : valid S.weights (m+1) l)
    (quiet : ∀ y∈l, ∀ w∈l, ∀ x∈W, y x=w x)
    (ready : Ready d A (price h n m)) (u : Related E V d A F H) :
    Marked (E∪W) (V∪W) d (output A (price h n m)) m
      (mark (base ι κ) ((evaluation ι κ).substitute F) ((evaluation ι κ).substitute H)
        (simplex l)) := by
  obtain ⟨v,rfl⟩ := Gauge.list_of_length e.1
  exact on_image h (valid_fin e) (fun _ hx i j =>
    quiet _ (List.mem_ofFn.mpr ⟨i,rfl⟩) _ (List.mem_ofFn.mpr ⟨j,rfl⟩) _ hx) ready u rfl

theorem Marked.slice (k : n<Fintype.card J) (b i : J)
    (ready : Ready d A (price h n n)) (u : Marked E V d A n z) :
    Terms (Marked (E∪S.region i) (V∪S.region i) d (output A (price h n n)) n)
      (2^n * Selectors.width J n) (pieces S κ b i z) := by
  obtain ⟨F,H,w,rfl⟩ := u
  have e : (whole n).length=n+1 := List.length_ofFn
  apply (S.slice_pair (evaluation ι κ) (injective ι κ) b i F H e k).relax
  rintro _ ⟨l,⟨a,f⟩,rfl⟩
  exact image_list S h f a ready w

theorem Marked.prism (ready : Ready d A (price h n (n+1))) (u : Marked E V d A n z) :
    Terms (Marked E V d (output A (price h n (n+1))) (n+1))
      (2^n * Selectors.cost J (n+1)) (path S κ z) := by
  obtain ⟨F,H,w,rfl⟩ := u
  have e : (whole n).length=n+1 := List.length_ofFn
  apply (S.track_pair (evaluation ι κ) (injective ι κ) F H e).relax
  rintro _ ⟨l,a,rfl⟩
  have t := image_list (W:=∅) S h a (fun _ _ _ _ _ hx => False.elim hx) ready w
  rwa [Set.union_empty,Set.union_empty] at t

end Color

end HaefligerThurston.Fourier.Graph
