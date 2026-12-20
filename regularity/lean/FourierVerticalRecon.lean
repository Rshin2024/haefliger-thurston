import FourierVerticalNarrowRoom
/-!
# Returning a physical narrow estimate to the same compact test
-/
noncomputable section
namespace HaefligerThurston.Fourier.Vertical
open Filter Real Smooth AffinePlot AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff RealInnerProductSpace
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open ThinArray ThinArray.Slit Slot Slot.Boxes
variable {ι I : Type} [Fintype ι] {n r m k b : ℕ}
    {A B C : ℕ→ℝ} {d δ ε ρ : ℝ} {a : Weight I}

variable {X Y Z : Stage ι I} {F G : Map ι I n} {W : Witness a}

open FiniteSlot
variable [DecidableEq ι] [Nonempty ι] {x y : X.Entry a n}

variable {T : ℝ} {d₀ : X.allowed} {s : Finset X.allowed}

omit [Nonempty ι] in
lemma Zone.into {i : I} {z : Space ι} (h : Zone X d₀ s W T δ i z) (e : 0≤T) (d : 0<δ) :
    frame X.tag z∈X.cells.allowed X.coordinates d₀ s W (X.outRadius T) (2*δ) i := by
  obtain ⟨v,b,q,c,u⟩ := h
  refine ⟨X.out_norm e v,b.interior d.le,?_⟩
  have w := ((X.first_coordinate q i z).le.trans u).trans
    (mul_le_mul_of_nonneg_left (X.out_le e) (exp_pos _).le)
  rcases c with rfl|a
  · exact Or.inl w
  exact Or.inr ⟨q,a,w⟩

lemma Narrow.receive (e : 0≤T) (d : 0<δ)
    (h : ∀ᶠ i in cofinite, ∀ t z, (x.slot i).val t z ≠ (y.slot i).val t z →
      Zone X d₀ s W T δ i z) : Narrow d₀ s x y := by
  apply (X.cells.relation_iff X.coordinates d₀ (room_bound I X.tag) X.centered s
    (L:=defaultWidth I X.tag) x.germ y.germ).mpr
  have a : represent x.germ x.slot := x.rep
  have b : represent y.germ y.slot := y.rep
  refine ⟨_,_,a,b,W,X.outRadius T,2*δ,e.trans (X.out_le e),by positivity,?_⟩
  filter_upwards [h] with i k
  intro t z q
  apply congrArg (frame X.tag)
  by_contra u
  have c := (k t _ u).into e d
  rw [Slot.Boxes.frame,Equiv.apply_symm_apply] at c
  exact q c

namespace Link

def extend (b : Link X Y) (v : X.allowed) : Y.allowed :=
  ⟨⟨v.val.axis,fun i j h => v.val.fixed i j (b.reserve h)⟩,fun i => b.axes _ (v.property i)⟩

omit [DecidableEq ι] [Nonempty ι] in
lemma extend_axis (b : Link X Y) (v : X.allowed) : (b.extend v).val.axis=v.val.axis := rfl

end Link

lemma Narrow.pull (e : Narrow d₀ s x y) (w : Fin (m+1)→Point n) :
    Narrow d₀ s (x.pull w) (y.pull w) := by
  let b := (X.cells.layers X.coordinates d₀ a).patch s
  apply (b.physical_pair (x.pull w).germ (y.pull w).germ).mpr
  exact Rect.sample ((b.physical_pair x.germ y.germ).mp e) w


end HaefligerThurston.Fourier.Vertical
