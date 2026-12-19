import FullSlotProjectedMap

/-!
# Actual projected inclusion, normalized projected chains and vertical vanishing
-/

noncomputable section
namespace HaefligerThurston.Fourier.Vertical.Stage
open Filter Real Smooth AffinePlot
open scoped Classical Topology ContDiff RealInnerProductSpace
open ThinArray ThinArray.Slit Slot Slot.Boxes Assembly
open Placement.Linear (ordinary)
variable {ι I : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {n p : ℕ}
  (X : Stage ι I) (a : Weight I)

abbrev signedSlots := (X.splicing a).signedSlots (X.full a).tests
  (X.respects_compact a) (X.respects_sheet a)

def directionIncl (u : X.allowed) :
    ChainMap (X.directionSlots a u).Q (X.compactSlots a).Q :=
  (X.splicing a).projectedIncl (P:=X.directionSource a u) (R:=X.compact a)
    (fun j => (X.direction_le a u j).trans ((X.full a).tests.compact.included j))
    (X.respects_direction a u).source (X.respects_compact a).target

theorem projected_comparison (u : X.allowed) (hp : 0 < p)
    (low : Family.Low I (Free ({X.index}:Set ι)) p)
    (e : Basis.AcyclicBelow (ordinary (Space ι)).complex p) (hn : n+1 ≤ p) :
    Function.Bijective ((X.directionIncl a u).map (n+1)) :=
  (X.splicing a).projected_bijective _ (X.respects_direction a u).source
    (X.respects_compact a).target (X.compare_relative a u hp low e) hn
    (X.direction_detect a u hp low e hn)

theorem signed_vanish (hp : 0 < p) (low : Family.Low I (Free ({X.index}:Set ι)) p)
    (e : Basis.AcyclicBelow (ordinary (Space ι)).complex p) (j : X.selectedAxis) (hn : n ≤ p) :
    Subsingleton ((X.signedSlots a).Q.H n) := by
  have : Subsingleton ((_root_.HaefligerThurston.Vertical.domain (X.full a).tests).C.H n) :=
    X.selected_zero a hp low e j hn
  apply (X.signedSlots a).lower
  exact Function.Injective.subsingleton
    (_root_.HaefligerThurston.Vertical.equivalence (X.full a).tests n).injective

theorem signed_detect [IsEmpty X.selectedAxis] (hp : 0 < p)
    (low : Family.Low I (Free ({X.index}:Set ι)) p)
    (e : Basis.AcyclicBelow (ordinary (Space ι)).complex p) (hn : n+1 ≤ p) :
    (X.signedSlots a).mask.Detect (n+1) :=
  FiniteSlot.Splicing.signed_detect (X.respects_compact a) (X.respects_sheet a)
    (X.compact_detect a hp low e hn)

theorem signed_lift {z : I → (FiniteSlot.model (Space ι)).A}
    (h : z ∈ (X.signedSlots a).Q.cycles n) :
    ∃ v ∈ (_root_.HaefligerThurston.Vertical.normalized (X.full a).tests).C.cycles n,
      (X.full a).evaluate v = z :=
  (X.signedSlots a).lift_cycle n h

end HaefligerThurston.Fourier.Vertical.Stage
