import AdjustInitial

/-! The result on words meets the hypotheses for the height reduction. -/
noncomputable section
namespace HaefligerThurston.Sheets.Adjust
open Smooth Fourier Fourier.Graph Fourier.Graph.Color AffinePlot
open Refinement Refinement.Tuples Localize
open scoped Diagram Classical
variable {ι I J X : Type} [Fintype ι] {n m j k r p t : ℕ}
    {A B : ℕ → ℝ} {d δ ε : ℝ} {D D' : Gate ι p t} {R : Gauge.Rates}
    {S : Set (Space ι)} {g : Point n → AffinePlot.Sheets.Lifts ι}
    {F : Gauge.Plots ι X} {v : Fin (n+1) → X} {l : List ι}
    {y : Bundle ι}
open Wall Paths Finsupp
variable {Q : DiagramFilling (Sheets.W ι) p}
    {C : Localize.Control D Q} {J₀ : Q.Index → List ι}
    {f : ℕ → ℕ} {b a : ℕ} {i : Q.Index}


variable [DecidableEq ι] [Nonempty ι]
    {R₀ : DiagramFilling (acting ι) p} {c : Localize.Control D R₀}
    {v : ℕ → Cut.Col ι R₀.Index (Bundle ι)}

theorem before (e : Result c k f v) (h : 0<p)
    (a : (c.label R₀.root).walls ⊆ primaryWalls ι p)
    (w : Terms (Tower.Light.occupant D) b R₀.value) :
    Before e.control (fun i => i.1) k b f := by
  have g := first_mark w h
  refine ⟨rfl,?_,?_,e.valid,?_,⟨g.2,by simp⟩⟩
  · intro i j u
    rcases Cut.over_iff.mp (Cut.moves R₀.X i) j u with ⟨t,_⟩|⟨t,_⟩
    · exact fun _ m => t.mem m
    · rw [t]
      exact List.Subset.refl _
  · intro m
    apply (e.terms m).relax
    rintro _ ⟨i,n,z,w,⟨u,_,_,t⟩,rfl⟩
    exact ⟨i,n,z,w,⟨u,t⟩,rfl⟩
  · exact g.1.relax (fun _ u => Saved.less u a (Nat.zero_le k) (by omega))

def stepCost (ι : Type) [Fintype ι] (p : ℕ) := Sheets.required ι p + 4

end HaefligerThurston.Sheets.Adjust
