import ValueBalanced
import PathsCollapsed

/-! Actual ordinary and simultaneous placements eliminate all edges.
The scale dominating the address weight is identical on both ends. -/
noncomputable section
namespace HaefligerThurston.Paths.Batch.Scale
open Fourier Fourier.Tower Smooth
open Fourier.Vertical (Pattern)
open Receipt (Reindex)
open Placement.Linear (Relabel slots)
open scoped Classical Diagram
variable {ι J I U : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {b : Bootstrap.Parameters} {Q : Round.Plan ι b} {τ : Trace Q J}
  {L : Tower.Levels τ.family} {t m a r n h k : ℕ} {R : Gauge.Rates}
  {B : Batch τ L t R m a I} (s : B.Scale)
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  (P : ∀ U : Type, Receipt.Prior ι U F (n+1)) (e : Space ι ≃L[ℝ] ℝ × F)

open Placement.Linear (Below)
variable {D H : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  (low : Below (D × H) (n+1)) {c : ThinArray.Weight I} {w : ThinArray.Witness c}

theorem ordinary_balanced (o : I) : s.Balanced (s.stations.ordinaryValue o low) := by
  intro j x
  let S := s.selected (B.fromLane j) (B.fromLane_inj j)
  have v : (s.inLane j).Parallel S.defaultPlan s.stations.defaultPlan := ⟨fun _ => rfl,rfl,rfl⟩
  have t : (s.outLane j).Parallel S.defaultPlan s.stations.defaultPlan := ⟨fun _ => rfl,rfl,rfl⟩
  exact (S.ordinary_natural t o low x).trans (S.ordinary_natural v o low x).symm

theorem simultaneous_balanced (u : w.val = s.L₀) (d : Assembly.Rates.Dominates s.D s.L₀) :
    s.Balanced (s.stations.simultaneousValue (w:=w) u low) := by
  intro j x
  let S := s.selected (B.fromLane j) (B.fromLane_inj j)
  have v : (s.inLane j).Parallel S.defaultPlan s.stations.defaultPlan := ⟨fun _ => rfl,rfl,rfl⟩
  have t : (s.outLane j).Parallel S.defaultPlan s.stations.defaultPlan := ⟨fun _ => rfl,rfl,rfl⟩
  exact (S.simultaneous_natural (w:=w) t u u d low x).trans
    (S.simultaneous_natural (w:=w) v u u d low x).symm

variable [Fintype (Pattern ι Q.d)] (g : B.Good r) (hr : 0 < r) (v : Q.d=n+1)
  {G : Type} [AddCommGroup G] {f : (slots s.weight ℝ F).Q.H (n+1) →+ G}

theorem initial_zero (d : s.Balanced f) :
    f (s.valuation P e 0 ((s.V 0).cls (n+1) (s.initialCycle g hr v)))=0 :=
  s.collapse_after g hr P e v f (s.balanced_matches P e f g d)

end HaefligerThurston.Paths.Batch.Scale
