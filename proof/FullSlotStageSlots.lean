import FullSlotStageSplice
import FullSlotDetect

/-!
# Actual projected complexes in the slit diagram
-/

noncomputable section
namespace HaefligerThurston.Fourier.Vertical.Stage
open Filter Real Smooth AffinePlot
open scoped Classical Topology ContDiff RealInnerProductSpace
open ThinArray ThinArray.Slit Slot Slot.Boxes Assembly
open Placement.Linear (ordinary)
variable {ι I : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {n p : ℕ}
  (X : Stage ι I) (a : Weight I)

abbrev directionSlots (u : X.allowed) :=
  (X.splicing a).slots (X.directionSource a u) (X.respects_direction a u).source

abbrev supportedSlots :=
  (X.splicing a).slots (X.supported a) (X.respects_compact a).source

abbrev compactSlots :=
  (X.splicing a).slots (X.compact a) (X.respects_compact a).target

abbrev observedSlots :=
  (X.splicing a).slots (X.full a).tests.observed
    (FiniteSlot.Splicing.observed _ (X.respects_compact a) (X.respects_sheet a))

theorem supported_low (hp : 0 < p) (low : Family.Low I (Free ({X.index}:Set ι)) p)
    (e : Basis.AcyclicBelow (ordinary (Space ι)).complex p) :
    Basis.AcyclicBelow (X.supported a).C p :=
  fun _ _ hn => (X.compare_compact a hp low e).vanish hn.le (X.relative_zero a hp low e hn)

theorem direction_low (u : X.allowed) (hp : 0 < p)
    (low : Family.Low I (Free ({X.index}:Set ι)) p)
    (e : Basis.AcyclicBelow (ordinary (Space ι)).complex p) :
    Basis.AcyclicBelow (X.directionSource a u).C p :=
  fun _ _ hn => (X.compare_relative a u hp low e).vanish hn.le (X.relative_zero a hp low e hn)

theorem direction_detect (u : X.allowed) (hp : 0 < p)
    (low : Family.Low I (Free ({X.index}:Set ι)) p)
    (e : Basis.AcyclicBelow (ordinary (Space ι)).complex p) (hn : n+1 ≤ p) :
    (X.directionSlots a u).mask.Detect (n+1) :=
  (X.respects_direction a u).detect (fun i h k => X.direction_low a u hp low e i h (k.trans_le hn))

theorem supported_detect (hp : 0 < p) (low : Family.Low I (Free ({X.index}:Set ι)) p)
    (e : Basis.AcyclicBelow (ordinary (Space ι)).complex p) (hn : n+1 ≤ p) :
    (X.supportedSlots a).mask.Detect (n+1) :=
  (X.respects_compact a).detect (fun i h k => X.supported_low a hp low e i h (k.trans_le hn))

theorem compact_detect (hp : 0 < p) (low : Family.Low I (Free ({X.index}:Set ι)) p)
    (e : Basis.AcyclicBelow (ordinary (Space ι)).complex p) (hn : n+1 ≤ p) :
    (X.compactSlots a).mask.Detect (n+1) :=
  (X.respects_compact a).target_detect
    (fun i h k => X.supported_low a hp low e i h (k.trans_le hn)) (X.compare_compact a hp low e) hn

theorem projected_selected_zero (hp : 0 < p) (low : Family.Low I (Free ({X.index}:Set ι)) p)
    (e : Basis.AcyclicBelow (ordinary (Space ι)).complex p) (j : X.selectedAxis) (hn : n ≤ p) :
    Subsingleton ((X.observedSlots a).Q.H n) :=
  (X.observedSlots a).lower _ (X.selected_zero a hp low e j hn)

theorem projected_lower (hp : 0 < p) (low : Family.Low I (Free ({X.index}:Set ι)) p)
    (e : Basis.AcyclicBelow (ordinary (Space ι)).complex p) (hn : n < p) :
    Subsingleton ((X.compactSlots a).Q.H n) :=
  (X.compactSlots a).lower _ (X.relative_zero a hp low e hn)

def viaDirection (u : X.allowed) (hp : 0 < p) (low : Family.Low I (Free ({X.index}:Set ι)) p)
    (e : Basis.AcyclicBelow (ordinary (Space ι)).complex p) (hn : n+1 ≤ p) :
    (X.directionSlots a u).Q.H (n+1) ≃+ (X.compactSlots a).Q.H (n+1) :=
  (((X.directionSlots a u).comparison _ (X.direction_detect a u hp low e hn)).symm.trans
    (AddEquiv.ofBijective _ ((X.compare_relative a u hp low e).compare _ hn))).trans
    ((X.compactSlots a).comparison _ (X.compact_detect a hp low e hn))

end HaefligerThurston.Fourier.Vertical.Stage
