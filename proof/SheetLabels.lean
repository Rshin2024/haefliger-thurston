import SheetVisible

/-! The repeated sheet indices reserve at most their length in
additional coordinates. The analytic directions are unchanged. -/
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


def reserve (s : Localize.Label ι p) (l : List ι) : Localize.Label ι p :=
  { s with reserved := s.reserved ∪ l.toFinset }

omit [Nonempty ι] [Fintype ι] in
lemma room {s : Localize.Label ι p} (a : s.budget n) (l : List ι) :
    (reserve s l).budget (l.length+n) := by
  have e := Finset.card_union_le s.reserved l.toFinset
  have t := List.toFinset_card_le l
  dsimp only [reserve,Localize.Label.budget] at *
  omega

omit [Nonempty ι] in
lemma same {s u : Localize.Label ι p} (a : s.Edge u) (l : List ι) :
    (reserve s l).Edge (reserve u l) := by
  refine ⟨a.sym,Finset.union_subset_union a.smaller (Finset.Subset.refl _),a.included,?_⟩
  intro j h
  exact a.fixed j (fun e => h (Finset.mem_union_left _ e))

omit [Nonempty ι] in
lemma remove {q l : List ι} (s : Localize.Label ι p) (a : Face l q) :
    (reserve s l).Edge (reserve s q) := by
  refine ⟨fun _ t => t,Finset.union_subset_union (Finset.Subset.refl _) ?_,
    Set.Subset.rfl,fun _ _ => rfl⟩
  intro i e
  exact List.mem_toFinset.mpr (a.mem (List.mem_toFinset.mp e))

def address (C : Localize.Control D R) (i : Cut.All ι R.Index) :=
  reserve (C.label i.2) i.1

namespace Result
variable (g : Result C k f₀ y₀)

def diagram : DiagramFilling (W ι) p where
  Index := Cut.All ι R.Index
  h := Cut.degree R.h
  X := Cut.matrix R.X ι
  stage := Cut.level R.stage
  np := Cut.row_nearby _ R.np
  keep := visible R.keep
  vis := visibility _ R.vis
  root := ([],R.root)
  bottom := by simp [Cut.degree,R.bottom]
  first := R.first
  value := focus ι R.value
  pieces := y₀
  fill := by
    have t := g.filling
    rw [destination,target,Cut.line_one] at t
    exact t

end Result
end HaefligerThurston.Sheets
