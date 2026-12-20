import FourierVerticalPreserve
/-!
# A canonical finite-slot deck operation determined only by two anchors
-/
noncomputable section
namespace HaefligerThurston.Fourier.Vertical
open Filter Real Smooth AffinePlot AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff RealInnerProductSpace
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open ThinArray ThinArray.Slit Slot Slot.Boxes
variable {ι I : Type} [Fintype ι] {n r m k b : ℕ}
    {A B C : ℕ→ℝ} {d δ ε ρ : ℝ} {a : Weight I}

open FiniteSlot
variable {f g : FinPlot ι n} {X Y Z : Stage ι I}

variable {α β : ι→ℝ}

def Transport (α β : ι→ℝ) (f g : FinPlot ι n) :=
  ∃ δ : ℝ, 0<δ ∧ ∀ s t, dist s t≤δ → ∀ z,
    travel g.val s t z=beat f s t (Graph.Sheet.change β α z)+z

lemma Transport.unique {g' : FinPlot ι n} (e : Transport α β f g) (k : Transport α β f g') :
    g=g' := by
  obtain ⟨δ,d,a⟩ := e
  obtain ⟨ε,b,h⟩ := k
  exact same_plot (lt_min d b) (fun s t p z =>
    (a _ _ (le_min_iff.mp p).1 z).trans (h _ _ (le_min_iff.mp p).2 z).symm)

def changePlotAt (α β : ι→ℝ) (f : FinPlot ι n) : FinPlot ι n :=
  if h : ∃ g, Transport α β f g then h.choose else f

lemma Transport.change (h : Transport α β f g) : changePlotAt α β f=g := by
  have e : ∃ y, Transport α β f y := ⟨g,h⟩
  rw [changePlotAt,dite_eq_left e]
  exact e.choose_spec.unique h

lemma changePlotAt_self (α : ι→ℝ) (f : FinPlot ι n) : changePlotAt α α f=f :=
  Transport.change ⟨1,zero_lt_one,fun s t _ z => by
    rw [Graph.Sheet.identity,beat,sub_add_cancel]⟩

lemma changePlotAt_base (α β : ι→ℝ) (n : ℕ) :
    changePlotAt α β (FiniteSlot.Plot.base : FinPlot ι n)=FiniteSlot.Plot.base :=
  Transport.change ⟨1,zero_lt_one,fun _ _ _ _ => by
    rw [beat,show travel (FiniteSlot.Plot.base : FinPlot ι n).val = fun _ _ z => z from rfl,
      sub_self,zero_add]⟩

lemma Develop.at_anchors (e : Develop X Y f g) : changePlotAt X.anchor Y.anchor f=g :=
  Transport.change e

variable [Nonempty ι]

lemma changePlotAt_eq (h : Link X Y) (e : Fits X f) :
    changePlotAt X.anchor Y.anchor f=changePlot h e :=
  (developed h e).at_anchors

lemma changePlotAt_fits (h : Link X Y) (e : Fits X f) :
    Fits Y (changePlotAt X.anchor Y.anchor f) := by
  rw [changePlotAt_eq h e]
  exact (developed h e).fits h e

lemma changePlotAt_pull (h : Link X Y) (e : Fits X f) (w : Fin (m+1)→Point n) :
    changePlotAt X.anchor Y.anchor (f.pull w)=(changePlotAt X.anchor Y.anchor f).pull w := by
  rw [changePlotAt_eq h e]
  exact ((developed h e).pull w).at_anchors

lemma changePlotAt_comp (h : Link X Y) (k : Link Y Z) (e : Fits X f) :
    changePlotAt Y.anchor Z.anchor (changePlotAt X.anchor Y.anchor f)=changePlotAt X.anchor Z.anchor f := by
  have b := developed h e
  rw [changePlotAt_eq h e]
  exact (changePlotAt_eq k (b.fits h e)).trans (b.chain (developed k (b.fits h e))).at_anchors.symm

namespace Actor
variable (u : Actor a X Y r) (i : I)

lemma execute_at (e : Fits X f) (v : Fin (m+1)→Point r) (w : Fin (m+1)→Point n) :
    u.execute i e v w=u.applyTo i v ((changePlotAt X.anchor Y.anchor f).pull w) := by
  rw [←changePlotAt_pull u.link e,changePlotAt_eq u.link (e.pull w)];rfl

lemma change (b : Link Y Z) (e : Fits X f)
    (v : Fin (m+1)→Point r) (w : Fin (m+1)→Point n) :
    changePlotAt Y.anchor Z.anchor (u.execute i e v w)=
      u.applyTo i v ((changePlotAt X.anchor Z.anchor f).pull w) := by
  rw [changePlotAt_eq (u.link.trans b) e]
  exact (u.commute i v b (e.pull w) (developed u.link (e.pull w))
    ((developed (u.link.trans b) e).pull w)).at_anchors

end Actor

end HaefligerThurston.Fourier.Vertical
