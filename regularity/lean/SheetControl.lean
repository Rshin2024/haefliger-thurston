import SheetLabels

/-! Actual estimates for the new differential, with every repeated
exterior label tracked by the reserve. -/
noncomputable section
namespace HaefligerThurston.Sheets
open Smooth Fourier Fourier.Graph Fourier.Graph.Color
open Refinement Refinement.Tuples Localize
open scoped Diagram Classical
variable {ι κ Λ X : Type} [Fintype ι] {n m j k p t : ℕ}
    {A : ℕ → ℝ} {d : ℝ} {E : Set (Graph.Ω ι)}
    {F H : Palette ι κ (Fin (n+1))}
    {z : Cycle ι κ}
open Color.Source
variable {y : Bundle ι} 

variable {D : Gate ι p t} {V : Markers ι p} {l : List ι}

open Paths Wall Finsupp
variable {I : Type} {q : I → ℕ}
    {X₀ : Matrix (Diagram.shape (Graph.act ι)) q}
    {R : DiagramFilling (acting ι) p}

variable {C : Localize.Control D R} {v : Cut.Col ι R.Index (Bundle ι)}
    {s a b u w : ℕ}

variable {f₀ : ℕ → ℕ}

variable {y₀ z₀ : ℕ → Cut.Col ι R.Index (Bundle ι)}

variable [DecidableEq ι] [Nonempty ι]


def actorTest (C : Localize.Control D R) (u : Cut.All ι R.Index) :=
  Cut.entry (Cut.degree R.h) (portion D (address C) (Cut.level R.stage) u)
    (Cut.degree R.h u - 1)

theorem actor_rows (C : Localize.Control D R) (u : Cut.All ι R.Index)
    (e : (address C u).active) (w : Cut.degree R.h u ≤ p+2) :
    Terms (actorTest C u) (p+2+C.price (Cut.level R.stage u))
      ((Cut.matrix R.X ι).row u) := by
  obtain ⟨l,i⟩ := u
  change l.length+R.h i≤p+2 at w
  change Terms _ _ (Cut.row R.X (l,i))
  rw [Cut.row]
  dsimp only
  apply Terms.add
  · apply Terms.enlarge _ (show l.length≤p+2 by omega)
    apply Diagram.Grid.counted (Diagram.Grid.faces_width l) (Cut.tensor (single i 1))
    intro q h
    rw [Cut.tensor_word,Cut.line_one]
    refine ⟨(q,i),0,1,?_,⟨e,remove (C.label i) h,Near.self ..,D.unit _ _⟩,rfl⟩
    have r := h.length
    dsimp only [Cut.degree];omega
  · by_cases g : R.h i=0
    · rw [Left.row_zero R.X _ g,map_zero,map_zero]
      exact Terms.empty
    rw [sign_natural]
    apply Terms.signed
    apply (C.row i e (by omega)).change
    rintro _ ⟨b,n,z,d,⟨h,a,t,f⟩,rfl⟩
    rw [Cut.line_one]
    refine ⟨(l,b),n,z,?_,⟨h,same a l,t,f⟩,rfl⟩
    dsimp only [Cut.degree];omega

namespace Result
variable (g : Result C k f₀ y₀)

def control : Localize.Control D g.diagram where
  label := address C
  price n := p+2+C.price n
  mono _ _ h := Nat.add_le_add_left (C.mono h) _
  root := C.root
  start := C.start
  budget i := room (C.budget i.2) _
  row := actor_rows C

lemma full (a : C.covers Set.univ) : g.control.covers Set.univ :=
  fun i => a i.2

end Result
end HaefligerThurston.Sheets
