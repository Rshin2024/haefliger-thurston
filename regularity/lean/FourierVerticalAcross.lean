import FourierVerticalAt
import ReindexStage
/-!
# Comparison of actor values and changes of deck across unrelated families of slots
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

open Receipt.Reindex (atIndex)
variable {J K : Type} {S : Stage ι J} {T : Stage ι K}

/-- Only the physical cut data enter period transport. -/
structure Next (X : Stage ι I) (T : Stage ι K) : Prop where
  reserve : T.reserved ⊆ X.reserved
  fixed : ∀ j∉X.reserved, T.anchor j=X.anchor j
  keep : ∀ j k, (j,k)∈T.tag.walls → ∃ l, (j,l)∈X.tag.walls ∧
    Graph.center X.N l=Graph.center T.N k
  gap : T.gap≤X.gap

lemma Link.next (h : Link X Y) : Next X Y := ⟨h.reserve,h.fixed,h.keep,h.gap⟩

lemma Link.pull (h : Link X Y) (f : J→I) : Link (atIndex X f) (atIndex Y f) :=
  ⟨fun j => h.axes (f j),h.flags,h.reserve,h.fixed,h.keep,h.gap⟩

lemma Next.after {f : J→I} (h : Link (atIndex X f) S) : Next X S :=
  ⟨h.reserve,h.fixed,h.keep,h.gap⟩

namespace Next

def destination (e : Next X T) : Stage ι I where
  N := T.N
  tag := T.tag
  covers := T.covers
  flags := ∅
  selected := Set.empty_subset _
  axes := X.axes
  free := X.free
  passive i v b j a := X.passive i v b j (e.reserve a)
  index := X.index

lemma link (e : Next X T) : Link X e.destination :=
  ⟨fun _ => le_rfl,Set.empty_subset _,e.reserve,e.fixed,e.keep,e.gap⟩

lemma fits (e : Next X T) (h : Fits X f) (b : X.anchor=T.anchor) : Fits T f := by
  have a : Develop X e.destination f f := by
    change Transport X.anchor T.anchor f f
    rw [←b]
    exact Develop.identity X f
  exact a.fits e.link h

variable [Nonempty ι]

lemma change (e : Next X T) (h : Fits X f) :
    Fits T (changePlotAt X.anchor T.anchor f) := by
  have p := changePlotAt_fits e.link h
  rw [show e.destination.anchor=T.anchor from rfl] at p
  exact p

lemma pull (e : Next X T) (h : Fits X f) (w : Fin (m+1)→Point n) :
    changePlotAt X.anchor T.anchor (f.pull w)=(changePlotAt X.anchor T.anchor f).pull w :=
  changePlotAt_pull e.link h w

omit [Nonempty ι] in
lemma trans (h : Next X S) (k : Next S T) : Next X T :=
  ⟨k.reserve.trans h.reserve,
    fun j e => (k.fixed j (fun t => e (h.reserve t))).trans (h.fixed j e),
    fun j l e => by
      obtain ⟨l',u,v⟩ := k.keep j l e
      obtain ⟨l'',s,t⟩ := h.keep j l' u
      exact ⟨_,s,t.trans v⟩,k.gap.trans h.gap⟩

lemma compose (h : Next X S) (k : Next S T) (e : Fits X f) :
    changePlotAt S.anchor T.anchor (changePlotAt X.anchor S.anchor f)=changePlotAt X.anchor T.anchor f :=
  by
    have b : Next h.destination T := ⟨k.reserve,k.fixed,k.keep,k.gap⟩
    have p := changePlotAt_comp h.link b.link e
    rwa [show h.destination.anchor=S.anchor from rfl,show b.destination.anchor=T.anchor from rfl] at p

end Next

namespace Actor
variable [Nonempty ι] (u : Actor a X Y r) (i : I)

lemma changeAcross (b : Next Y T) (e : Fits X f)
    (v : Fin (m+1)→Point r) (w : Fin (m+1)→Point n) :
    changePlotAt Y.anchor T.anchor (u.execute i e v w)=
      u.applyTo i v ((changePlotAt X.anchor T.anchor f).pull w) :=
  u.change i b.link e v w

lemma changeAt {s : J→I} (b : Link (atIndex Y s) S) (e : Fits X f)
    (v : Fin (m+1)→Point r) (w : Fin (m+1)→Point n) :
    changePlotAt Y.anchor S.anchor (u.execute i e v w)=
      u.applyTo i v ((changePlotAt X.anchor S.anchor f).pull w) :=
  u.changeAcross i (Next.after b) e v w

lemma across {T : Stage ι J} {d : Weight J} (c : Actor d S T k) (j : J)
    (e : Fits X f) (h : Fits S f) (v : Fin (m+1)→Point r) (t : Fin (m+1)→Point k)
    (w : Fin (m+1)→Point n) (p : X.anchor=S.anchor) (q : Y.anchor=T.anchor)
    (k : ∀ z, u.g i (bary v z)=c.g j (bary t z)) :
    u.execute i e v w=c.execute j h t w := by
  rw [u.execute_at,c.execute_at,p,q]
  apply same_plot zero_lt_one
  intro s t _ z
  rw [apply_travel,apply_travel,k,k]

end Actor

end HaefligerThurston.Fourier.Vertical
