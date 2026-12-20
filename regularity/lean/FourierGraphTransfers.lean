import FourierGraphMarked
/-!
# Sharp supports and joint estimates for the mesh and its prism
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

variable [Nonempty ι] {J : Type} [Fintype J] [Nonempty J]
   {z : Chains ι} (S : Selectors (Ω ι) J) (h : ∀ w∈S.weights, SmoothWeight w)

abbrev pieces (S : Selectors (Ω ι) J) (b i : J) :=
  S.slice (actual ι) (Diagram.Grid.injects (ι:=ι)) b i

abbrev track (S : Selectors (Ω ι) J) := S.track (actual ι) (Diagram.Grid.injects (ι:=ι))

theorem slice (k : n<Fintype.card J) (b i : J)
    (ready : Ready d A (price h n n)) (u : Marked E d A n z) :
    Terms (Marked (E∪S.region i) d (output A (price h n n)) n)
      (2^n * Selectors.width J n) (pieces S b i z) := by
  obtain ⟨F,H,w,rfl⟩ := u
  have e : (whole n).length=n+1 := List.length_ofFn
  apply (S.slice_pair (actual ι) Diagram.Grid.injects b i F H e k).relax
  rintro _ ⟨l,⟨a,f⟩,rfl⟩
  exact on_image h w ready f a rfl

theorem prism (ready : Ready d A (price h n (n+1))) (u : Marked E d A n z) :
    Terms (Marked E d (output A (price h n (n+1))) (n+1))
      (2^n * Selectors.cost J (n+1)) (track S z) := by
  obtain ⟨F,H,w,rfl⟩ := u
  have e : (whole n).length=n+1 := List.length_ofFn
  apply (S.track_pair (actual ι) Diagram.Grid.injects F H e).relax
  rintro _ ⟨l,a,rfl⟩
  have t := on_image (V:=∅) h w ready a (fun _ _ _ _ _ hx => False.elim hx) rfl
  rwa [Set.union_empty] at t

end HaefligerThurston.Fourier.Graph
