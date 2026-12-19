import FourierVerticalArrow
/-!
# Positivity and compressed translations for the degree-zero placement
-/
noncomputable section
namespace HaefligerThurston.Fourier.Vertical
open Filter Real Smooth AffinePlot AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff RealInnerProductSpace
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open ThinArray ThinArray.Slit Slot Slot.Boxes
variable {ι I : Type} [Fintype ι] {n r m k b : ℕ}
    {A B C : ℕ→ℝ} {d δ ε ρ : ℝ} {a : Weight I}

variable {X Y : Stage ι I}

namespace Actor
variable (u : Actor a X Y r)

def Positive := ∀ i t, AffinePlot.Sheets.Positive (u.g i t)

structure Placement : Prop where
  positive : u.Positive
  small : ∀ i z, ‖fderiv ℝ ((u.L i).symm ∘ offsetAt u.L u.g i) z‖ ≤ 1/8
  narrow : ∃ w : Witness a, ∀ n, ∃ C : ℝ, ∀ i v, v∈X.axes i →
    Rapid.Size (fun z => ⟪v,offsetAt u.L u.g i z⟫) n (C*exp (-w.val i)*‖v‖)

end Actor

namespace Stage
variable (X : Stage ι I) (a : Weight I) [DecidableEq ι] [Nonempty ι] {p : ℕ}

theorem tail_lower (hp : 0<p) (low : Family.Low I (Free ({X.index}:Set ι)) p)
    (hn : n<p) : (X.full a).tail.Fills n :=
  Rect.fills X.cells X.coordinates X.chosen a (defaultWidth I X.tag) X.point
    (room_bound I X.tag) (fun _ _ => le_rfl) hp low hn

theorem full_lower (hp : 0<p) (low : Family.Low I (Free ({X.index}:Set ι)) p)
    (ordinary : Assembly.Basis.AcyclicBelow (Placement.Linear.ordinary (Space ι)).complex p)
    (hn : n<p) : (X.full a).tests.Fills n :=
  FiniteSlot.Full.fills ordinary (fun _ _ ht => X.tail_lower a hp low ht) hn

theorem full_top {Z : Type} [Finite Z] (hp : 0<p) (low : Family.Low I (Free ({X.index}:Set ι)) p)
    (ordinary : Assembly.Basis.AcyclicBelow (Placement.Linear.ordinary (Space ι)).complex p)
    (H : X.selectedAxis→AddSubgroup (FreeAbelianGroup Z)) (k : X.selectedAxis) (h : H k=⊤) :
    Subsingleton ((X.domain a H).C.H p) :=
  FiniteSlot.Full.selected_vanish ordinary (fun _ _ ht => X.tail_lower a hp low ht)
    (Rect.selected_one X.cells X.coordinates X.chosen a (defaultWidth I X.tag) X.point
      (room_bound I X.tag) (fun _ _ => le_rfl) hp low H k h) _ h

end Stage

end HaefligerThurston.Fourier.Vertical
