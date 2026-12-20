import DevelopmentLane

/-! Naturality of one event in the chart of any reachable destination. -/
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
namespace Scale
variable {B} (s : B.Scale) (g : B.Good n)
  (j : Color ι Q.d m) [Nonempty (B.Lane j)] (i : B.Lane j)

omit [Nonempty (B.Lane j)] in
lemma source_permitted {z : (space ι).A} (h : z ∈ kept (B.singletonStage (B.fromLane j i))) :
    z ∈ admissible (B.startScreen j).stage := by
  rw [←B.from_stage j i] at h
  exact h.1

lemma lane_map {d : B.Station}
    (h : Link (B.singletonStage (B.toLane j i)) (B.singletonStage d))
    {z : (space ι).A} (a : z ∈ kept (B.singletonStage (B.fromLane j i))) :
    B.observeAt d (B.toLane j i) (s.operate g i.val z) =
      B.raisedAction i.val (B.observeAt d (B.fromLane j i) z) := by
  have b : Next (B.finishScreen j).stage (B.singletonStage d) :=
    Next.after (f:=fun _ : Unit => i) (by rw [B.to_stage];exact h)
  rw [s.operate_lane g j i,←fire_eq_follow,observeAt,observeAt,←B.to_stage j i,←B.from_stage j i]
  change _ = (Diagram.vertical (Development.principal ι)).act
    (Development.lift ι ((Manual.letters ι).atom (B.laneSymbol j i))) _
  rw [s.actor_symbol g j i]
  exact (s.actor_frames g j i).action b (source_permitted j i a)

lemma lane_keeps {z : (space ι).A} (a : z ∈ kept (B.singletonStage (B.fromLane j i))) :
    s.operate g i.val z ∈ kept (B.singletonStage (B.toLane j i)) := by
  rw [s.operate_lane g j i,←fire_eq_follow,←B.to_stage j i]
  exact kept_fire (s.laneActor g j) i (source_permitted j i a)

end Scale
end HaefligerThurston.Paths.Batch
