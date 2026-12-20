import ValueEndpoints
import PathsEdges

/-! Comparison of the edge values after any placement respecting
the two relabelings of a single matching. -/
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

variable {G : Type} [AddCommGroup G]
  (f : (slots s.weight ℝ F).Q.H (n+1) →+ G)

def Balanced :=
  ∀ (j : Color ι Q.d m) (x : (slots (s.startWeight j) ℝ F).Q.H (n+1)),
    f (((s.outLane j).projected ℝ F).map (n+1) x) =
      f (((s.inLane j).projected ℝ F).map (n+1) x)

variable [Fintype (Pattern ι Q.d)]

def placed (h : ℕ) : (s.V h).H (n+1) →+ G :=
  f.comp (s.valuation P e h)

theorem balanced_matches (g : B.Good r) (d : s.Balanced f) :
    s.Matched g (s.placed P e f 0) (s.placed P e f 1) := by
  intro j h x y z
  have b : degree j = 0 := by have a := B.rank_gain_nonempty j;omega
  let w := (s.readLane j x).cyc (n+1) z
  obtain ⟨u,k,l⟩ := Development.Shift.edge (s.laneActor g j) (P _) e
    (s.laneActor_placement g j) b w
  refine ⟨(s.writeMap j y).cyc (n+1) u,congrArg (s.writeMap j y).f k,?_⟩
  rw [placed,placed,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,
    ←Assembly.ChainMap.map_cls,s.write_value P e j y,s.source_value P e j x,l,d j]
  rfl

theorem placed_unmarked : s.NoMarked (s.placed P e f 1) := by
  intro z S h
  change f ((s.maskFamily 1 (s.valuation P e 1) z).value S)=0
  rw [s.mask_marked P e z S h,map_zero]

theorem placed_edges (g : B.Good r) (d : s.Balanced f) :
    Collapse.Edges B.height s.V (n+1) (s.totalStep g) (s.placed P e f 0) :=
  s.matched_edges g _ _ (s.balanced_matches P e f g d) (s.placed_unmarked P e f)

end HaefligerThurston.Paths.Batch.Scale
