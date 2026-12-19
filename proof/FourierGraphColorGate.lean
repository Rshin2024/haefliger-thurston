import FourierGraphColorChange
import ChainRules
/-!
# Transport of simultaneous color estimates at the actual cut budgets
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

variable {z : Cycle ι κ} {F H : Palette ι κ (Fin (n+1))}

open Localize
variable {N b a : ℕ} {D : Localize.Gate ι N b} {U L H' K : Markers ι N}
    {q : Gauge.Tag ι} {S : Set (Space ι)} {R : Gauge.Rates}


lemma from_actor (h : Localize.Actor ε R S d n q) : Coefficient S R d ε n q := by
  obtain ⟨F,h,rfl⟩ := h
  exact ⟨_,⟨h⟩,rfl⟩

lemma to_actor (h : Coefficient S R d ε n q) : Localize.Actor ε R S d n q := by
  obtain ⟨F,h,rfl⟩ := h
  exact ⟨_,h.clauses,rfl⟩

lemma enough (h : Localize.Suitable d A) : Enough d A :=
  ⟨h.cost,h.positive,h.unit,h.base⟩

lemma allows {E V : Set (Ω ι)} (h : Localize.Allows ε E V) : Moves E V ε :=
  fun x hx g hg => h g hg x hx

lemma Good.weaken (h : Good E d A F) (v : V ⊆ E) (hd : 0≤d) (e : d≤c)
    (a : A≤B) (b : ∀ r,0≤B r) : Good V c B F :=
  ⟨fun i => smooth_weaken (h.small i) hd e a b,fun i j => (h.same i j).restrict v⟩

lemma Single.weaken (h : Single E d A n z) (v : V ⊆ E) (hd : 0≤d) (e : d≤c)
    (a : A≤B) (b : ∀ r,0≤B r) : Single V c B n z := by
  obtain ⟨F,h,rfl⟩ := h
  exact ⟨_,h.weaken v hd e a b,rfl⟩

lemma Marked.weaken {E' V' : Set (Ω ι)}
    (h : Marked E V d A n z) (u : E' ⊆ E) (v : V' ⊆ V) (hd : 0≤d) (e : d≤c)
    (a : A≤B) (b : ∀ r,0≤B r) : Marked E' V' c B n z := by
  obtain ⟨F,H,h,rfl⟩ := h
  exact ⟨_,_,⟨h.left.weaken u hd e a b,h.right.weaken u hd e a b,
    fun i => (h.close i).restrict v⟩,rfl⟩

def Saved (D : Localize.Gate ι N b) (k j : ℕ) (U : Markers ι N) :=
  Single (protect U (tolerance N b) k) (D.bound j k) (D.high k) (κ:=κ)

def Kept (D : Localize.Gate ι N b) (k j : ℕ) (U L : Markers ι N) :=
  Marked (protect U (tolerance N b) k) (protect L (tolerance N b) k)
    (D.bound j k) (D.high k) (κ:=κ)

lemma Saved.retain (l : κ'→κ) (h : Saved D k j U n z) :
    Saved D k j U n ((Diagram.retainColors (act ι) l).pass z) :=
  Single.retain l h

lemma Kept.retain (l : κ'→κ) (h : Kept D k j U L n z) :
    Kept D k j U L n ((Diagram.retainColors (act ι) l).pass z) :=
  Marked.retain l h

lemma Kept.each (i : κ) (h : Kept D k j U L n z) :
    D.good k j L n ((Diagram.each (act ι) i).pass z) := Marked.each i h

lemma Saved.less (h : Saved D k j U n z)
    (l : H'⊆U) (v : k≤r) (a' : a+k≤j+r) : Saved D r a H' n z :=
  Single.weaken h (protect_mono (tolerance_pos ..).le l v) (D.pos _) (D.wider v a')
    (envelope_mono v) (Localize.positive ι D.rates N r)

lemma Kept.less (h : Kept D k j U L n z)
    (l : H'⊆U) (w : K⊆L) (v : k≤r) (a' : a+k≤j+r) : Kept D r a H' K n z :=
  Marked.weaken h (protect_mono (tolerance_pos ..).le l v)
    (protect_mono (tolerance_pos ..).le w v) (D.pos _) (D.wider v a')
    (envelope_mono v) (Localize.positive ι D.rates N r)

end Color

end HaefligerThurston.Fourier.Graph
