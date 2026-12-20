import SheetList

/-! The distinguished color, its complement and the labels retained
on each zero sheet. -/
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

abbrev Other (ι : Type) := {s : Set ι // s ≠ ∅}
abbrev Kept (i : ι) := {s : Set ι // i ∉ s}

def outside (ι : Type) : Other ι → Set ι := Subtype.val
def inside (i : ι) : Kept i → Set ι := Subtype.val

def origin (ι : Type) [Fintype ι] :=
  (Diagram.each (Graph.act ι) (∅ : Set ι)).pass

def forget (ι : Type) [Fintype ι] := restrictTo ι (outside ι)
def zeroSheet (i : ι) := restrictTo ι (inside i)

instance others [Nonempty ι] : Nonempty (Other ι) :=
  ⟨⟨Set.univ,Set.univ_nonempty.ne_empty⟩⟩

instance staying (i : ι) : Nonempty (Kept i) := ⟨⟨∅,by simp⟩⟩

def diagonal (ι κ : Type) [Fintype ι] := (Diagram.diagonal (Graph.act ι) κ).pass

lemma projects (i : κ) (z : Graph.Chains ι) :
    (Diagram.each (Graph.act ι) i).pass (diagonal ι κ z) = z := by
  rw [diagonal,←Diagram.Morph.comp_pass]
  exact Diagram.Morph.self_pass _

lemma single_color (y : Bundle ι) :
    restrictTo ι (fun _ : Unit => (∅:Set ι)) y = diagonal ι Unit (origin ι y) := by
  rw [origin,diagonal,←Diagram.Morph.comp_pass];rfl

lemma restrict_origin (i : ι) (y : Bundle ι) :
    (Diagram.each (Graph.act ι) (⟨∅,by simp⟩ : Kept i)).pass (zeroSheet i y) = origin ι y := by
  rw [zeroSheet,restrictTo,←Diagram.Morph.comp_pass];rfl

lemma kept_zero (i : ι) (e : zeroSheet i y = 0) : origin ι y = 0 := by
  rw [←restrict_origin i,e,map_zero]

def memberOf (l : List ι) (y : Bundle ι) :=
  forget ι y = 0 ∧ ∀ i∈l, zeroSheet i y = 0

lemma kernel {l : List ι} (a : l ≠ []) (b : memberOf l y) : origin ι y = 0 := by
  obtain ⟨i,h⟩ := List.exists_mem_of_ne_nil l a
  exact kept_zero _ (b.2 i h)

lemma weak {l u : List ι} (e : memberOf l y) (a : u ⊆ l) :
    memberOf u y := ⟨e.1,fun i h => e.2 i (a h)⟩

end HaefligerThurston.Sheets
