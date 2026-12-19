import DevelopmentTransform

/-! The square vanishes on all normalized seam-compatible chains,
independently of how they arose or what bounds hold on their lifts. -/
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
variable {B} (s : B.Scale) (g : B.Good n) {x : B.physicalArray} {d q : B.Station}

lemma local_square (h : B.validArray x) (d : B.Station) :
    B.raisedStep (B.observed d (s.totalStep g x)) d =
      B.raisedStep (B.raisedStep (B.observed d x)) d := by
  rw [B.raised_formula,B.raised_formula]
  congr 1
  · rw [observed,s.transformed g h (Link.refl (B.singletonStage d))]
  apply Finset.sum_congr rfl
  intro e he
  have v := B.mem_incoming.mp he
  subst d
  rw [observed,s.transformed g h (B.singleton_link e)]

theorem total_square (h : B.validArray x) : s.totalStep g (s.totalStep g x) = 0 := by
  funext d
  have v := (kept_iff.mp (s.stable g (s.stable g h) d)).2
  apply Development.Finite.faithful (B.packet.compression d) (α:=(B.singletonStage d).anchor) v
  change B.observeAt d d (s.totalStep g (s.totalStep g x) d) = 0
  rw [s.transformed g (s.stable g h) (Link.refl _),s.local_square g h,B.raised_step_square g]
  rfl

end Scale
end HaefligerThurston.Paths.Batch
