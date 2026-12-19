import DevelopmentSquare
import PathsLaneLayout

/-! The vertical comparison applies to the full physical filtration. -/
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

lemma total_valid {k : ℕ} (h : x ∈ Collapse.total B.height s.V k) : B.validArray x := by
  intro d
  let j := B.height d
  let c := B.pattern d
  let v : B.Piece j c := ⟨d,rfl,rfl⟩
  have w : B.restrict j c (Collapse.take B.height j x) ∈ (s.group j c).chain (k-j) := h.2 j c
  exact Development.Finite.signed_kept w v

theorem physical_layout (p : ℕ) : Collapse.Layout B.height s.V p (s.totalStep g) :=
  s.layout g (fun _ h => s.total_square g (s.total_valid h))

end Scale
end HaefligerThurston.Paths.Batch
