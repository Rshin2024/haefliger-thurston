import DevelopmentKept
import FullSlotFire
import PathsRaisedSquare

/-! Compare an entire lane with its expression in the lifted matrix. -/
noncomputable section
namespace HaefligerThurston.Paths.Batch
open Fourier Fourier.Tower Fourier.Vertical Smooth Sheets
open AffinePlot AffinePlot.Sheets
open Refinement Refinement.Tuples
open scoped Classical Diagram
open Development.Finite (space admissible record kept kept_iff kept_d kept_fire Frames)
open Development.Shift (fire_eq_follow)
variable {ι J I U : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {b : Bootstrap.Parameters} {Q : Round.Plan ι b} {τ : Trace Q J}
  {L : Tower.Levels τ.family} {t m a r n : ℕ} {R : Gauge.Rates}
  (B : Batch τ L t R m a I)

def observeAt (d q : B.Station) := record (B.packet.compression q)
  (B.singletonStage q).anchor (B.singletonStage d).anchor

def observed (d : B.Station) (x : B.physicalArray) : B.Station → Raised ι :=
  fun q => B.observeAt d q (x q)

def validArray (x : B.physicalArray) := ∀ q, x q ∈ kept (B.singletonStage q)

namespace Scale
variable {B} (s : B.Scale) (g : B.Good n)
  (j : Color ι Q.d m) [Nonempty (B.Lane j)] (i : B.Lane j)

lemma actor_frames :
    Frames (s.laneActor g j) i (B.packet.compression (B.fromLane j i))
      (B.packet.compression (B.toLane j i))
        (fun t => ((s.actual_actor j g).choose i t).val) := by
  intro t z
  change ((s.actual_actor j g).choose_spec.choose.g i t) z = _
  rw [(s.actual_actor j g).choose_spec.choose_spec.2.1]
  rfl

lemma actor_symbol :
    Development.lift ι ((Manual.letters ι).atom (B.laneSymbol j i)) =
      Development.Finite.symbol (fun t => ((s.actual_actor j g).choose i t).val) := by
  obtain ⟨F,_,k,u⟩ := (s.actual_actor j g).choose_spec.choose_spec.1 i
  rw [k,Graph.Color.draw,Development.draw_eq,Development.Finite.recovered u
    (Offer.small g.actors _).1]
  rfl

end Scale
end HaefligerThurston.Paths.Batch
