import ColorFactor

/-! Dependence of the three triangle terms on restricted palettes.
Reference equality is needed only on the good terms of the signed list. -/
noncomputable section
namespace HaefligerThurston.Sheets.Triangle
open Smooth Fourier Fourier.Graph Fourier.Graph.Color AffinePlot
open Refinement Refinement.Tuples Localize
open scoped Diagram Classical
variable {ι κ Λ X : Type} [Fintype ι] {n m j k r p t : ℕ}
    {A B : ℕ → ℝ} {d ε : ℝ} {E U V : Set (Graph.Ω ι)}
    {F H : Palette ι κ (Fin (n+1))} {f g : Paint ι 1}
    {z : Cycle ι κ} {y : Bundle ι}
lemma retain_item (l : Λ→κ) (u : κ → Point n → Actual ι) :
    restrictTo ι l (item u) = item (u ∘ l) := by
  rw [item,restrict_realize]
  rfl

lemma at_label {l : Λ→Set ι} (e : Color.restrict f l = Color.restrict g l) (i : Λ) :
    get f (l i) = get g (l i) := congrArg (fun H => get H i) e

lemma at_plot {l : Λ→Set ι} (e : Color.restrict f l = Color.restrict g l) (i : Λ) :
    current f (l i) = current g (l i) :=
  congrArg (fun x => normalizeAt (sample x id)) (at_label e _)

lemma common [Nonempty Λ] {l : Λ→Set ι}
    (a : Color.Good E d A f) (b : Color.Good E d A g)
    (e : Color.restrict f l = Color.restrict g l) :
    background E d A f = background E d A g := by
  let i := Classical.arbitrary Λ
  have u := b.same (l i) ∅
  rw [plots,←at_label e i] at u
  have v : equalOn E (get f ∅) (get g ∅) := (a.same ∅ (l i)).trans u
  rw [background,background,reference_eq v]

lemma cell_eq [Nonempty Λ] {l : Λ→Set ι}
    (a : Color.Good E d A f) (b : Color.Good E d A g)
    (e : Color.restrict f l = Color.restrict g l) :
    restrictTo ι l (cell E d A f) = restrictTo ι l (cell E d A g) := by
  rw [cell,cell,retain_item,retain_item]
  apply congrArg item
  funext i
  simp only [Function.comp_apply,surface,other,at_plot e i,common a b e]

lemma old_eq [Nonempty ι] (a : Color.Good E d A f) (b : Color.Good E d A g)
    (e : Color.restrict f (outside ι) = Color.restrict g (outside ι)) :
    old E d A f = old E d A g := by
  apply congrArg item
  funext i
  rw [other,other,common a b e]
  split
  · rfl
  · rename_i h
    exact at_plot e (⟨i,h⟩ : Other ι)

lemma small_eq (i : ι) (e : Color.restrict f (inside i) = Color.restrict g (inside i)) :
    small E d A f = small E d A g := by
  have t : get f ∅ = get g ∅ := at_label e (⟨∅,by simp⟩ : Sheets.Kept i)
  apply congrArg Edge.item
  funext x
  simp only [localEdge,current,background,plots,t]

end HaefligerThurston.Sheets.Triangle
