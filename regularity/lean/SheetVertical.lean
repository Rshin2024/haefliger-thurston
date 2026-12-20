import SheetAct

/-! End-to-end cost for the old vertical differential. -/
noncomputable section
namespace HaefligerThurston.Sheets
open Smooth Fourier Fourier.Graph Fourier.Graph.Color
open Refinement Refinement.Tuples Localize
open scoped Diagram Classical
variable {ι κ Λ X : Type} [Fintype ι] {n m j k r p t : ℕ}
    {A : ℕ → ℝ} {d : ℝ} {E : Set (Graph.Ω ι)}
    {F H : Palette ι κ (Fin (n+1))}
    {z : Cycle ι κ}
open Color.Source
variable {y : Bundle ι} {f h : Paint ι n}

variable {D : Gate ι p t} {V : Markers ι p} {l : List ι}

open Paths Wall Finsupp
variable {I : Type} {q : I → ℕ}
    {X₀ : Matrix (Diagram.shape (Graph.act ι)) q}
    {R : DiagramFilling (acting ι) p}

variable {C : Localize.Control D R} {v : Cut.Col ι R.Index (Bundle ι)}
    {s a b u w : ℕ}

def vPrice (p a : ℕ) := p+2 + a * 2^(p+2)

variable [DecidableEq ι]
theorem vertical_cost (h : Terms (term C s k a n) b v) (e : k<t) (q : n≤p+1) :
    Terms (term C s (k+1) (a+1) (n-1))
      (b*vPrice p (C.price a)) (vertical (W ι) R.X ι v) := by
  apply h.map
  rintro _ ⟨⟨l,i⟩,m,z,g,w,rfl⟩
  rw [vert_one]
  exact (vertical_one e q g w).add (vertical_actor e q g w)

end HaefligerThurston.Sheets
