import FullSlotPacketScreen
import PathsStation

/-!
# Packet terms after the genuine signed color section

One spare gate level suffices to absorb the cost of every ordered
face in the normalized list. No further width assumption is needed
for passing to the marked simultaneous chain group.
-/

noncomputable section
namespace HaefligerThurston.Fourier.Vertical.Screen
open Filter Real Smooth AffinePlot
open scoped Classical Topology ContDiff RealInnerProductSpace Diagram
open ThinArray ThinArray.Slit Slot Slot.Boxes Assembly
open Graph Graph.Color Paths
open Refinement.Tuples (Terms)

variable {ι J I : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {p : Bootstrap.Parameters} {Q : Tower.Round.Plan ι p} {τ : Tower.Trace Q J}
  {L : Tower.Levels τ.family} {t m r n b k : ℕ} {R : Gauge.Rates}
  {P : Paths.Packet τ L t R m b I}
  (X : Screen P P.key) {a : Weight I} (d : Rates.Dominates P.low a.val)
  {z : I → Sheets.Bundle ι}

lemma unpacked (P : Paths.Packet τ L t R m b I)
    (ht : k < t) (hn : n ≤ Q.d+2)
    (h : ∀ i, Terms (Saved (P.gate i) k (P.stage i) (P.label i).walls n) r (z i))
    (i : I) :
    Terms (Stage.admissible (P.chart i) (P.scale i) (Paths.Packet.envelope ι Q.d t R) n)
      (r*2^n) (Source.unpack ι _ (z i)) := by
  have hu : Terms (Saved (P.gate i) (t-1) (P.stage i) (P.label i).walls n) r (z i) :=
    (h i).relax (fun _ he => Saved.less he Set.Subset.rfl (by omega) (by omega))
  have he := Color.unpack hu (by omega) hn
  rw [show t-1+1=t by omega] at he
  apply he.relax
  rintro _ ⟨F,hF,_,rfl⟩
  refine ⟨F,?_,rfl⟩
  rw [← congrArg (Paths.Packet.envelope ι Q.d t) (P.rates i)]
  exact hF

theorem result (hs : P.Small) (ht : k < t) (hn : n ≤ Q.d+2)
    (h : ∀ i, Terms (Saved (P.gate i) k (P.stage i) (P.label i).walls n) r (z i))
    (l : ∀ i, Sheets.memberOf ((P.run i).flags (P.key i)) (z i)) :
    X.output d z ∈ (X.stage.signedSlots a).Q.chain n ∧
    (X.stage.signedSlots a).Q.d (X.output d z) =
      X.output d (fun i => Diagram.face (base ι (Set ι)) (z i)) :=
  X.view.result (P.frameAt d) (size d hs) (unpacked P ht hn h)
    (fun i => (h i).mem _ (fun _ e => Single.genuine e)) l X.selected_flags

def values (P : Paths.Packet τ L t R m b I) := fun i => (P.run i).value (P.key i)

theorem value_result (hs : P.Small) (ht : Sheets.Adjust.stepCost ι Q.d + Paths.reserve Q.d < t) :
    X.output d (values P) ∈ (X.stage.signedSlots a).Q.chain (Q.d+1-X.name.height.val) ∧
    (X.stage.signedSlots a).Q.d (X.output d (values P)) =
      X.output d (fun i => Diagram.face (base ι (Set ι)) (values P i)) := by
  apply X.result d hs ht (by omega) (r:=Paths.Launch.incidence ι Q.d m * Paths.Joint.size ι)
  · intro i
    rw [X.height i]
    exact (P.run i).common_terms (P.key i)
  exact fun i => (P.run i).value_marked _

end HaefligerThurston.Fourier.Vertical.Screen
