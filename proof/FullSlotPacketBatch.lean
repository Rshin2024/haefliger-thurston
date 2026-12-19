import FullSlotPacketTerms
import PathsScaleActor

/-!
# Station values in actual signed projected complexes

Each station has a fixed additive evaluation. The evaluation does
not depend on which uniform screen or proper weight is used to read
the station. Both ends of a lane can use the source weight.
-/

noncomputable section
namespace HaefligerThurston.Paths.Batch
open Fourier Fourier.Tower Fourier.Vertical Smooth Sheets Filter Assembly.Rates
open Refinement.Tuples
open scoped Classical Diagram

variable {ι J I U : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {p : Bootstrap.Parameters} {Q : Round.Plan ι p} {τ : Trace Q J}
  {L : Tower.Levels τ.family} {t m r n b : ℕ} {R : Gauge.Rates}
  (B : Batch τ L t R m b I)

def evaluateAt (u : B.Station) :=
  Fourier.Slot.Develop.read (Graph.Color.first (B.packet.label u)) (B.packet.compression u)

def compressed (u : B.Station) := B.evaluateAt u (B.value u)
def compressedFace (u : B.Station) := B.evaluateAt u ((W ι).d (B.value u))

lemma extra (g : B.Good r) (hr : 0 < r) :
    Adjust.stepCost ι Q.d + Paths.reserve Q.d < t := by
  have e := g.room
  omega

theorem selected_result {f : U → B.Station} {h : Tendsto f cofinite cofinite}
    (X : Screen (B.select f h) (B.select f h).key) {a : ThinArray.Weight U}
    (d : Dominates (B.select f h).low a.val) (g : B.Good r) (hr : 0 < r) :
    B.compressed ∘ f ∈ (X.stage.signedSlots a).Q.chain (Q.d+1-X.name.height.val) ∧
      (X.stage.signedSlots a).Q.d (B.compressed ∘ f) = B.compressedFace ∘ f := by
  have e (z : U → Bundle ι) :
      X.output d z = fun i => B.evaluateAt (f i) (z i) := by
    funext i
    rw [X.output_at,X.anchor i]
    rfl
  have t := X.value_result d (selected_small g f h) (B.extra g hr)
  rw [e,e] at t
  exact t

variable (j : Color ι Q.d m)

def endScreen : Screen (B.finishPacket j) (B.finishPacket j).key where
  name := (B.finishScreen j).name
  eligible := (B.finishPacket j).certified
  common := (B.finishScreen j).common

lemma end_stage : (B.endScreen j).stage = (B.finishScreen j).stage := rfl

lemma finish_view : View (B.finishScreen j).stage (B.finishPacket j).chart :=
  (B.endScreen j).view

namespace Scale

variable {B} (s : B.Scale) (j : Color ι Q.d m)

theorem start_result (g : B.Good r) (hr : 0 < r) :
    B.compressed ∘ B.fromLane j ∈
      ((B.startScreen j).stage.signedSlots (s.startWeight j)).Q.chain
        (Q.d+1-(B.startScreen j).name.height.val) ∧
    ((B.startScreen j).stage.signedSlots (s.startWeight j)).Q.d (B.compressed ∘ B.fromLane j) =
      B.compressedFace ∘ B.fromLane j :=
  B.selected_result (f:=B.fromLane j) (h:=(B.fromLane_inj j).tendsto_cofinite)
    (B.startScreen j) (s.source_fast j) g hr

theorem finish_result (g : B.Good r) (hr : 0 < r) :
    B.compressed ∘ B.toLane j ∈
      ((B.finishScreen j).stage.signedSlots (s.startWeight j)).Q.chain
        (Q.d+1-(B.finishScreen j).name.height.val) ∧
    ((B.finishScreen j).stage.signedSlots (s.startWeight j)).Q.d (B.compressed ∘ B.toLane j) =
      B.compressedFace ∘ B.toLane j :=
  B.selected_result (f:=B.toLane j) (h:=(B.toLane_inj j).tendsto_cofinite)
    (B.endScreen j) (s.target_fast j) g hr

end Scale
end HaefligerThurston.Paths.Batch
