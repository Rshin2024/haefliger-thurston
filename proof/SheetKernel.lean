import SheetBegin
import SheetFirst

/-! Coordinatewise subgroups and the simultaneous actor on a
varying number of colors. -/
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


abbrev painted (ι κ : Type) [Fintype ι] := (Diagram.diagonal (Graph.act ι) κ).left
abbrev W (ι : Type) [Fintype ι] := painted ι (Set ι)

def kernelAt (l : List ι) : AddSubgroup (Bundle ι) where
  carrier := {v | memberOf l v}
  zero_mem' := ⟨map_zero _,fun _ _ => map_zero _⟩
  add_mem' a b := ⟨by rw [map_add,a.1,b.1,add_zero],
    fun i h => by rw [map_add,a.2 i h,b.2 i h,add_zero]⟩
  neg_mem' a := ⟨by rw [map_neg,a.1,neg_zero],
    fun i h => by rw [map_neg,a.2 i h,neg_zero]⟩

lemma member_d (v : y ∈ kernelAt l) : (W ι).d y ∈ kernelAt l :=
  ⟨Color.kernel_face _ _ v.1,fun i h => Color.kernel_face _ _ (v.2 i h)⟩

lemma member_act (v : y ∈ kernelAt l) (a : Gauge.Tag ι) :
    (W ι).act a y ∈ kernelAt l :=
  ⟨Color.kernel_action _ _ _ v.1,fun i h => Color.kernel_action _ _ _ (v.2 i h)⟩

def entries {M : Type} [AddCommGroup M] (P : I → AddSubgroup M) :
    AddSubgroup (I →₀ M) where
  carrier := {v | ∀ i, v i ∈ P i}
  zero_mem' _ := AddSubgroup.zero_mem _
  add_mem' v w i := AddSubgroup.add_mem _ (v i) (w i)
  neg_mem' v i := AddSubgroup.neg_mem _ (v i)

lemma entries_one {M : Type} [AddCommGroup M] {P : I → AddSubgroup M} {v : M} {i : I}
    (u : v ∈ P i) : single i v ∈ entries P := by
  intro j
  by_cases e : j=i
  · subst j; rw [single_eq_same]; exact u
  rw [single_eq_of_ne e]
  exact AddSubgroup.zero_mem _

def marked (ι I : Type) [Fintype ι] : AddSubgroup (Cut.Col ι I (Bundle ι)) :=
  entries fun p => kernelAt p.1

lemma marked_line (l : List ι) (v : I →₀ Bundle ι)
    (a : ∀ i, v i ∈ kernelAt l) : Cut.line l v ∈ marked ι I := by
  apply each_mem
  intro i _
  rw [Cut.line_one]
  apply entries_one
  exact a i

end HaefligerThurston.Sheets
