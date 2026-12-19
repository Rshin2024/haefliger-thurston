import FourierSlotFullTests
import FullSlotSource
/-!
# A vertical object with specified permissible directions, seams and selected coordinates
-/
noncomputable section
namespace HaefligerThurston.Fourier.Vertical
open Filter Real Smooth AffinePlot AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff RealInnerProductSpace
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open ThinArray ThinArray.Slit Slot Slot.Boxes
variable {ι I : Type} [Fintype ι] {n r m k b : ℕ}
    {A B C : ℕ→ℝ} {d δ ε ρ : ℝ} {a : Weight I}

/-- Constant discrete data on a family of slots. The allowed directions can vary arbitrarily.
The chart index is a coordinate used to identify the comparison hyperplane. -/
structure Stage (ι I : Type) [Fintype ι] where
  N : ℕ
  tag : Localize.Label ι N
  covers : tag.Protected Set.univ
  flags : Set ι
  selected : flags ⊆ (tag.reserved:Set ι)
  axes : I→Submodule ℝ (Space ι)
  free : ∀ i, axes i≠⊥
  passive : ∀ i v, v∈axes i → ∀ j∈tag.reserved, v j=0
  index : ι

namespace Stage
variable (X : Stage ι I)

abbrev reserved := Base X.tag
abbrev selectedAxis := ↥X.flags
abbrev allowed := {v : assignment I X.tag // ∀ i,(v.axis i).vector∈X.axes i}

def point (j : X.selectedAxis) : X.reserved := ⟨j.val,X.selected j.property⟩
def anchor := Graph.Color.first X.tag
def gap := Slot.Boxes.width X.N

lemma gap_pos : 0<X.gap := width_pos _

lemma exists_direction : Nonempty X.allowed := by
  choose z hz e using fun i => Submodule.exists_mem_ne_zero_of_ne_bot (X.free i)
  let u := fun i => (⟨‖z i‖⁻¹ • z i,norm_smul_inv_norm (e i)⟩ : Axis ι)
  have hu (i) : (u i).vector∈X.axes i := (X.axes i).smul_mem _ (hz i)
  exact ⟨⟨u,fun i j h => X.passive _ _ (hu i) j h⟩,hu⟩

def chosen : X.allowed := Classical.choice X.exists_direction

variable [DecidableEq ι]

def coordinates (v : X.allowed) := views X.index v.val

lemma centered : (pieces I X.tag).Centered X.coordinates :=
  fun k i u => room_center (σ:=X.tag) X.index k i u.val

abbrev cells := pieces I X.tag
abbrev room := rooms X.tag.walls X.anchor X.reserved
abbrev model (a : Weight I) := Slot.Boxes.Model X.tag a

def tail (a : Weight I) :=
  Rect.equations X.cells X.coordinates X.chosen a (defaultWidth I X.tag) X.point

lemma compact_mark {x y : (X.model a).Plot n}
    {F G : I→FiniteSlot.Plot (Space ι) n} (p : represent x F) (q : represent y G)
    (e : (X.tail a).compact.same x y) :
    ∀ᶠ j in cofinite, FiniteSlot.Marked X.room.total (F j) (G j) := by
  obtain ⟨s,h⟩ := e
  obtain ⟨w,r,hr,t⟩ := compare p q h
  let δ := X.cells.floor * exp (-r)
  have hd : 0<δ := mul_pos X.cells.positive (exp_pos _)
  filter_upwards [t,distance_small p (_root_.half_pos hd)] with j u b
  have v : Outside (region X.tag (r+1+δ/2) (δ/2)) (F j).val (G j).val := by
    intro z t e r'
    have h := X.cells.inner X.coordinates X.chosen (room_bound I X.tag) X.centered
      s w hr j (u t z e)
    exact translate_inner (show frame X.tag z∈inner X.tag (r+1) δ from ⟨h.1,h.2.1⟩) (b r' z)
  have g := v.marked (F j).valid (G j).valid (region_compact ..)
    (region_subset (_root_.half_pos hd))
  rwa [FiniteSlot.Plot.normalized,FiniteSlot.Plot.normalized] at g

variable [Nonempty ι]

def full (a : Weight I) :
    FiniteSlot.Full I (Space ι) (Key X.tag) X.selectedAxis (Rect.action (X.model a)) where
  room _ := X.room
  seam _ := line X.tag
  sheet j _ := stripAt X.anchor j.val
  apart _ _ _ h := seam_out (included h)
  inside j _ := Slot.Boxes.strip (X.point j).property
  tail := X.tail a
  represents x F := represent x F
  base n := base _ _ n
  exists_rep x := exists_rep x
  congr := eventual
  sample h v := Slot.Boxes.sample h v
  equal := equal_iff
  compact h g v := X.compact_mark h g v
  selected j _ _ _ _ _ h g e := selected_mark (j:=X.point j) h g e

abbrev Entry (a : Weight I) (n : ℕ) := (X.full a).Entry n
abbrev modelOf (a : Weight I) := (X.full a).model
abbrev chains (a : Weight I) := (X.modelOf a).A
abbrev compact (a : Weight I) := (X.full a).tests.compact.target
abbrev supported (a : Weight I) := (X.full a).tests.compact.source
abbrev domain (a : Weight I) {W : Type} (H : X.selectedAxis→AddSubgroup (FreeAbelianGroup W)) :=
  (X.full a).tests.domain H

end Stage

end HaefligerThurston.Fourier.Vertical
