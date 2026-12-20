import FourierGraphFaces
/-!
# A common exterior condition on arbitrary simultaneous sheet labels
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


abbrev Palette (ι : Type) [Fintype ι] (κ X : Type) :=
  Diagram.Family (model (κ→Actual ι)) X

abbrev base (ι : Type) [Fintype ι] (κ : Type) := Diagram.colors (act ι) κ
abbrev Cycle (ι : Type) [Fintype ι] (κ : Type) := Diagram.Orbit (base ι κ)

def get (F : Palette ι κ X) (i : κ) : Model ι X where
  vertex a := F.vertex a i
  value t := F.value t i
  valid a := congrFun (F.valid a) i

def restrict (F : Palette ι κ X) (l : κ'→κ) : Palette ι κ' X where
  vertex a := F.vertex a ∘ l
  value t := F.value t ∘ l
  valid a := congrArg (· ∘ l) (F.valid a)

def plots (F : Palette ι κ (Fin (n+1))) (i : κ) := sample (get F i) id

def realize (F : Palette ι κ (Fin (n+1))) : Cycle ι κ :=
  Diagram.trace ((inclusion (base ι κ)).send F) (simplex (Graph.whole n))

def difference (F H : Palette ι κ (Fin (n+1))) :=
  mark (base ι κ) F H (simplex (Graph.whole n))

lemma difference_eq (F H : Palette ι κ (Fin (n+1))) :
    difference F H = realize F - realize H := rfl

structure Good (E : Set (Ω ι)) (d : ℝ) (A : ℕ→ℝ)
    (F : Palette ι κ (Fin (n+1))) : Prop where
  small : ∀ i, Smooth d A (normalizeAt (plots F i))
  same : ∀ i j, Same E (plots F i) (plots F j)

structure Related (E V : Set (Ω ι)) (d : ℝ) (A : ℕ→ℝ)
    (F H : Palette ι κ (Fin (n+1))) : Prop where
  left : Good E d A F
  right : Good E d A H
  close : ∀ i, Same V (plots F i) (plots H i)

def Single (E : Set (Ω ι)) (d : ℝ) (A : ℕ→ℝ) (n : ℕ) (z : Cycle ι κ) :=
  ∃ F : Palette ι κ (Fin (n+1)), Good E d A F ∧ z=realize F

def Marked (E V : Set (Ω ι)) (d : ℝ) (A : ℕ→ℝ) (n : ℕ) (z : Cycle ι κ) :=
  ∃ F H : Palette ι κ (Fin (n+1)), Related E V d A F H ∧ z=difference F H

variable {z : Cycle ι κ} {F H : Palette ι κ (Fin (n+1))}

lemma Single.genuine (h : Single E d A n z) : z∈Diagram.Grid.genuine (base ι κ) := by
  obtain ⟨F,_,rfl⟩ := h
  exact ⟨Diagram.trace F (simplex (Graph.whole n)),Diagram.Morph.pass_trace ..⟩

lemma Marked.genuine (h : Marked E V d A n z) : z∈Diagram.Grid.genuine (base ι κ) := by
  obtain ⟨F,H,_,rfl⟩ := h
  exact Diagram.Grid.good _ _ _

lemma Good.restrict (h : Good E d A F) (l : κ'→κ) :
    Good E d A (Color.restrict F l) :=
  ⟨fun i => h.small (l i),fun i j => h.same (l i) (l j)⟩

lemma Related.restrict (h : Related E V d A F H) (l : κ'→κ) :
    Related E V d A (Color.restrict F l) (Color.restrict H l) :=
  ⟨h.left.restrict _,h.right.restrict _,fun i => h.close (l i)⟩

lemma Good.sheets {a : ι→ℝ} {ρ : ℝ} (h : Good E d A F)
    (c : Sheet.seam a ρ ⊆ E) (u : d*A 1 ≤ 1/4) :
    Sheet.Colors a ρ d A (plots F) :=
  ⟨u,h.small,fun i j => (h.same i j).restrict c⟩

end Color

end HaefligerThurston.Fourier.Graph
