import FullSlotOverlapCompare

/-!
# A single simultaneous cycle in two different strip directions
-/

noncomputable section
namespace HaefligerThurston.Fourier.Vertical.Stage
open Filter Real Smooth AffinePlot
open scoped Classical Topology ContDiff RealInnerProductSpace
open ThinArray ThinArray.Slit Slot Slot.Boxes Assembly
open Placement.Linear (ordinary)
variable {ι I : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {n p : ℕ}
  (X : Stage ι I) (a : Weight I) (u v : X.allowed)

def commonTest := (X.full a).restrict (FiniteSlot.Layers.initial
  (FiniteSlot.Overlap.common X.cells X.coordinates u v a) (X.model a))

abbrev commonSource := (X.commonTest a u v).source

theorem common_to (hp : 0 < p) (low : Family.Low I (Free ({X.index}:Set ι)) p)
    (e : Basis.AcyclicBelow (ordinary (Space ι)).complex p) (t : X.allowed) (ht : t = u ∨ t = v) :
    FiniteSlot.Computes (X.commonSource a u v) (X.directionSource a t) p := by
  let A := FiniteSlot.Overlap.common X.cells X.coordinates u v a
  let B := X.cells.layers X.coordinates t a
  have r (k) (hk : 0 < k) (kp : k ≤ p) : Resolution (A.patch ∅).mark (B.patch ∅).mark k :=
    FiniteSlot.Overlap.to_strip X.cells X.coordinates u v hk
      (fun b i hi ik => low b i hi (ik.trans_le kp)) t ht
  have f : (B.patch ∅).mark ≤ (X.model a).val := X.cells.within X.coordinates t a _ ∅
  exact FiniteSlot.Full.enlargement (D:=X.full a) e
    (FiniteSlot.Overlap.first_subtest (A:=A) (B:=B) (Y:=X.model a) (r _ hp le_rfl).le f)
    (FiniteSlot.Full.strip_subtest (X:=X.full a) (R:=X.cells)
      (B:=X.coordinates) (j:=t) (X.tail_direction a t))
    (FiniteSlot.Overlap.first_comparison f hp r)

theorem common_cycle (hp : 0 < p) (low : Family.Low I (Free ({X.index}:Set ι)) p)
    (e : Basis.AcyclicBelow (ordinary (Space ι)).complex p)
    {z : I → (FiniteSlot.model (Space ι)).A}
    (hz : z ∈ (X.directionSlots a u).Q.cycles p) :
    ∃ y : X.chains a, y ∈ (X.directionSource a u).C.cycles p ∧
      y ∈ (X.directionSource a v).C.cycles p ∧
      (X.full a).evaluate y ∈ (X.directionSlots a u).Q.cycles p ∧
      (X.full a).evaluate y ∈ (X.directionSlots a v).Q.cycles p ∧
      (X.full a).evaluate y - z ∈ (X.directionSlots a u).Q.bounds p := by
  obtain ⟨x,hx,rfl⟩ := (X.directionSlots a u).lift_cycle p hz
  have f := X.common_to a u v hp low e u (.inl rfl)
  have g := X.common_to a u v hp low e v (.inr rfl)
  obtain ⟨y,hy,hb⟩ := f.onto le_rfl hx
  have h₁ := (into f.inside).onCycles p hy
  have h₂ := (into g.inside).onCycles p hy
  refine ⟨y,h₁,h₂,(X.directionSlots a u).project.onCycles p h₁,
    (X.directionSlots a v).project.onCycles p h₂,?_⟩
  have h := (X.directionSlots a u).project.onBounds p hb
  change (X.full a).evaluate (y-x) ∈ _ at h
  rwa [map_sub] at h

theorem common_projected (hp : 0 < p) (low : Family.Low I (Free ({X.index}:Set ι)) p)
    (e : Basis.AcyclicBelow (ordinary (Space ι)).complex p)
    {z : I → (FiniteSlot.model (Space ι)).A}
    (hz : z ∈ (X.directionSlots a u).Q.cycles p) :
    ∃ w ∈ (X.directionSlots a u).Q.cycles p, w ∈ (X.directionSlots a v).Q.cycles p ∧
      w-z ∈ (X.directionSlots a u).Q.bounds p := by
  obtain ⟨_,_,_,h⟩ := X.common_cycle a u v hp low e hz
  exact ⟨_,h⟩

end HaefligerThurston.Fourier.Vertical.Stage
