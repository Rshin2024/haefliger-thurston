import DevelopmentEvent

/-! The enlarged operation seen from one terminal chart. -/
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

lemma compare_event (e : B.Event) (v : (space ι).A) (hv : v ∈ kept (B.singletonStage (B.src e)))
    (h : Link (B.singletonStage (B.dst e)) (B.singletonStage d)) :
    B.observeAt d (B.dst e) (s.operate g e v) =
      B.raisedAction e (B.observeAt d (B.src e) v) := by
  let i : B.Lane (B.color e) := ⟨e,rfl⟩
  let : Nonempty (B.Lane (B.color e)) := ⟨i⟩
  exact s.lane_map g (B.color e) i h hv

lemma keeps (e : B.Event) (v : (space ι).A) (hv : v ∈ kept (B.singletonStage (B.src e))) :
    s.operate g e v ∈ kept (B.singletonStage (B.dst e)) := by
  let i : B.Lane (B.color e) := ⟨e,rfl⟩
  let : Nonempty (B.Lane (B.color e)) := ⟨i⟩
  exact s.lane_keeps g (B.color e) i hv

lemma total_at (x : B.physicalArray) (q : B.Station) :
    s.totalStep g x q = sign _ (B.height q) ((space ι).d (x q)) +
      ∑ e ∈ B.incoming q, B.amount e • s.operate g e (x (B.src e)) := rfl

theorem stable (h : B.validArray x) : B.validArray (s.totalStep g x) := by
  intro d
  rw [s.total_at]
  apply AddSubgroup.add_mem _ (sign_mem _ (kept_d (h d)))
  apply sum_mem
  intro e he
  rw [←B.mem_incoming.mp he]
  exact AddSubgroup.zsmul_mem _ (s.keeps g e _ (h _)) _

theorem transformed (h : B.validArray x)
    (a : Link (B.singletonStage q) (B.singletonStage d)) :
    B.observeAt d q (s.totalStep g x q) = B.raisedStep (B.observed d x) q := by
  rw [s.total_at,B.raised_formula,map_add,sign_natural,map_sum]
  congr 1
  · exact congrArg (sign _ (B.height q))
      (Development.Finite.commute (B.packet.compression q) a.next (kept_iff.mp (h q)).1)
  apply Finset.sum_congr rfl
  intro e he
  have k := B.mem_incoming.mp he
  subst q
  rw [map_zsmul]
  exact congrArg (B.amount e • ·) (s.compare_event g e _ (h _) a)

end Scale
end HaefligerThurston.Paths.Batch
