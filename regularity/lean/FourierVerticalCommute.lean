import FourierVerticalTransit
/-!
# Costed commutation of a left actor with the next deck adjustment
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

open Graph

lemma Periods.change {x y : Space ι} (e : Periods Y ρ x y) (h : Link X Y) :
    Periods X ρ (Sheet.change Y.anchor X.anchor x) (Sheet.change Y.anchor X.anchor y) := by
  refine ⟨by rw [Sheet.preserve,Sheet.preserve,e.same],?_⟩
  intro j k
  have a : x j≠y j := by
    intro r
    apply k
    rw [Sheet.change_coord,Sheet.change_coord,Sheet.index,Sheet.index,Sheet.index,Sheet.index,r]
  obtain ⟨b,u⟩ := e.moves j a
  exact ⟨h.reserve b,(u.left h).change Y⟩

namespace Actor
variable (u : Actor a X Y r) (i : I) (v : Fin (n+1)→Point r)
    {x y : FinPlot ι n} {s t : Point n}

lemma compare (b : Link Y Z) (p : Point r) (z : Space ι)
    (h : Deckwise X (X.gap-Y.gap) (beat f s t)) :
    beat f s t (Sheet.change Z.anchor X.anchor ((u.g i p).symm z)) =
      beat f s t (Sheet.change Y.anchor X.anchor ((u.g i p).symm z+delta Y Z z)) := by
  have k := (delta_periods b (u.inverse_margin i p z)).change u.link
  rw [Sheet.composite] at k
  exact h.same k

lemma swap (b : Link Y Z)
    (h : Deckwise X (X.gap-Y.gap) (beat f s t))
    (d : ∀ z, travel x.val s t z=advance X Y f s t z)
    (e : ∀ z, travel y.val s t z=advance X Z f s t z) (z : Space ι) :
    travel (u.applyTo i v y).val s t z=advance Y Z (u.applyTo i v x) s t z := by
  let w := delta Y Z z
  have a : w∈Lattice (standard ι) := delta_deck Y Z z
  have k : ∀ j∉Y.reserved, w j=0 := fun _ r => delta_zero b r _
  rw [apply_travel,advance,beat,apply_travel,e,change_eq Y Z z,u.inverse_deck i _ a k,d,
    advance,advance,u.compare i b (bary v t) z h]
  rw [←add_assoc,u.deck i _ _ _ a k]
  abel

theorem commute (b : Link Y Z) (k : Fits X f) (d : Develop X Y f x) (e : Develop X Z f y) :
    Develop Y Z (u.applyTo i v x) (u.applyTo i v y) := by
  obtain ⟨ρ,c,h⟩ := k.short_collar (ρ:=X.gap-Y.gap) Y.gap_pos (by linarith)
  obtain ⟨δ,a,p⟩ := d
  obtain ⟨ε,x,q⟩ := e
  refine ⟨_,lt_min c (lt_min a x),fun s t z => ?_⟩
  rw [le_min_iff,le_min_iff] at z
  exact u.swap i v b (h _ _ z.1).2 (p _ _ z.2.1) (q _ _ z.2.2)

end Actor

end HaefligerThurston.Fourier.Vertical
