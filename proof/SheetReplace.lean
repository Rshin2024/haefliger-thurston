import SheetReference

/-! Replacing an arbitrary set of colors by the common reference.
Any retained color can be used to read the exterior class. -/
noncomputable section
namespace HaefligerThurston.Sheets
open Smooth Fourier Fourier.Graph Fourier.Graph.Color
open Refinement Refinement.Tuples Localize
open scoped Diagram Classical
variable {ι κ Λ X : Type} [Fintype ι] {n m j k r p t : ℕ}
    {A : ℕ → ℝ} {d : ℝ} {E : Set (Graph.Ω ι)}
    {F H : Palette ι κ (Fin (n+1))}
    {z : Cycle ι κ}

def replace (E : Set (Graph.Ω ι)) (d : ℝ) (A : ℕ→ℝ) (u : κ→Prop) (i : κ)
    (F : Palette ι κ (Fin (n+1))) :=
  combine (fun j => if u j then reference E d A (get F i) else get F j)

lemma replaced (u : κ→Prop) (i j : κ) :
    get (replace E d A u i F) j = if u j then reference E d A (get F i) else get F j := rfl

lemma good_replace (h : Color.Good E d A F) (u : κ→Prop) (i : κ) :
    Color.Good E d A (replace E d A u i F) := by
  have a := has_reference (E:=E) (f:=get F i) (d:=d) (A:=A) (h.small i)
  have e (j : κ) : fit d A (get (replace E d A u i F) j) ∧
      equalOn E (get F i) (get (replace E d A u i F) j) := by
    rw [replaced]
    split
    · exact a
    · exact ⟨h.small _,h.same i j⟩
  exact ⟨fun j => (e j).1,fun j k => Same.trans (Same.symm (e j).2) (e k).2⟩

lemma restrict_replace (h : Color.Good E d A F) (u : κ→Prop) (i : κ)
    (l : Λ→κ) (b : Λ) :
    Color.restrict (replace E d A u i F) l =
      replace E d A (u ∘ l) b (Color.restrict F l) := by
  apply ext
  intro j
  change get (replace E d A u i F) (l j) = _
  rw [replaced,replaced,Function.comp_apply]
  rw [reference_eq (E:=E) (f:=get F i) (g:=get F (l b)) (h.same i (l b))]
  rfl

lemma changes {u v : κ→Prop} {l : Λ→κ} (i : κ) (h : ∀ j, u (l j) ↔ v (l j)) :
    Color.restrict (replace E d A u i F) l = Color.restrict (replace E d A v i F) l := by
  apply ext
  intro j
  change get (replace E d A u i F) (l j) = get (replace E d A v i F) (l j)
  rw [replaced,replaced]
  simp only [h j]

lemma untouched (i : κ) (F : Palette ι κ (Fin (n+1))) :
    replace E d A (fun _ => False) i F = F := by
  apply ext
  intro j
  rw [replaced,ite_eq_right (by simp)]

end HaefligerThurston.Sheets
