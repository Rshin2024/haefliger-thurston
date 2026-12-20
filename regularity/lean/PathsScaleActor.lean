import PathsScalePacket

/-! Selected readings and matching actors with the raised weight.
The target reading also accepts the pulled-back source weight. -/

noncomputable section
namespace HaefligerThurston.Paths.Batch.Scale
open Fourier Fourier.Tower Smooth Sheets Filter Assembly.Rates Real
open Refinement Refinement.Tuples
open scoped Classical Diagram

variable {ι J I U : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {b : Bootstrap.Parameters} {Q : Round.Plan ι b} {τ : Trace Q J}
  {L : Tower.Levels τ.family} {t m a r n : ℕ} {R : Gauge.Rates}
  {B : Batch τ L t R m a I} (s : B.Scale)
open Placement.Linear (Relabel Rows)
open Fourier.Vertical AffinePlot AffinePlot.Sheets

variable (f : U → B.Station) (h : Tendsto f cofinite cofinite)

def witness : ThinArray.Witness s.weight := B.packet.reweight s.dominates

def frame := B.packet.frameAt s.dominates
def selectedFrame := (B.select f h).frameAt (s.take_fast f h)

theorem reading (a : B.Good n) (F : U → Graph.Color.Palette ι (Set ι) (Fin (r+1)))
    (g : ∀ i, Graph.Color.Fits (B.packet.gate (f i)) (B.stage (f i)) t (B.packet.label (f i)) (F i)) :
    Nonempty (Spectral.Reading (s.selectedFrame f h) (B.select f h).scale
      (Packet.envelope ι Q.d t R) F) :=
  (B.select f h).readingAt (s.take_fast f h) (selected_small a f h) F g

variable (j : Color ι Q.d m)

def sourceFrame := (B.startPacket j).frameAt (s.source_fast j)
def targetFrame := (B.finishPacket j).frameAt (s.target_fast j)

theorem source_reading (a : B.Good n) (F : B.Lane j → Graph.Color.Palette ι (Set ι) (Fin (r+1)))
    (g : ∀ i, Graph.Color.Fits ((B.startPacket j).gate i) ((B.startPacket j).stage i)
      t ((B.startPacket j).label i) (F i)) :
    Nonempty (Spectral.Reading (s.sourceFrame j) (B.startPacket j).scale
      (Packet.envelope ι Q.d t R) F) :=
  (B.startPacket j).readingAt (s.source_fast j) (selected_small a _ _) F g

theorem target_reading (a : B.Good n) (F : B.Lane j → Graph.Color.Palette ι (Set ι) (Fin (r+1)))
    (g : ∀ i, Graph.Color.Fits ((B.finishPacket j).gate i) ((B.finishPacket j).stage i)
      t ((B.finishPacket j).label i) (F i)) :
    Nonempty (Spectral.Reading (s.targetFrame j) (B.finishPacket j).scale
      (Packet.envelope ι Q.d t R) F) :=
  (B.finishPacket j).readingAt (s.target_fast j) (selected_small a _ _) F g

theorem actual_actor [Nonempty (B.Lane j)] (a : B.Good n) :
    ∃ (g : B.Lane j → Point (degree j) → Lifts ι)
      (f : Actor (s.startWeight j) (B.startScreen j).stage
        (B.finishScreen j).stage (degree j)),
      Offer.Presents (B.startPacket j) (B.finishPacket j).key (B.laneSymbol j) (degree j) g ∧
        f.g=physical (B.startPacket j) (B.finishPacket j).key g ∧
        f.L=ratioOf (B.startPacket j) (B.finishPacket j).key ∧ f.Placement := by
  obtain ⟨g,b,w⟩ := Offer.realize (B.startPacket j) (B.finishPacket j).key (B.laneSymbol j)
    a.actors (B.lane_events j) (B.gain_lane j)
  exact ⟨g,Packet.actorAt (s.source_fast j) w (B.startScreen j) (B.finishScreen j),
    b,rfl,rfl,Packet.placementAt ..⟩

end HaefligerThurston.Paths.Batch.Scale
