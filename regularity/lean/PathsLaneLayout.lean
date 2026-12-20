import PathsLaneGrade

/-! The actual total grading, before using flatness. This works in
all degrees. The filtration layout for one chosen degree then only
needs the square at the next degree above the filling. -/

noncomputable section
namespace HaefligerThurston.Paths.Batch.Scale
open Fourier Fourier.Tower Smooth Sheets Filter
open Fourier.Vertical (Pattern Screen)
open Collapse (Slice)
open Refinement Refinement.Tuples
open scoped Classical Diagram

variable {ι J I U : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {b : Bootstrap.Parameters} {Q : Round.Plan ι b} {τ : Trace Q J}
  {L : Tower.Levels τ.family} {t m a r n : ℕ} {R : Gauge.Rates}
  {B : Batch τ L t R m a I} (s : B.Scale)
open Collapse (total Below)
variable {p : ℕ} (g : B.Good r)

lemma diagonal_restrict (h : ℕ) (z : B.physicalArray) :
    Collapse.take B.height h (B.diagonalPart z) =
      sign _ h ((s.V h).d (Collapse.take B.height h z)) := by
  funext i
  rw [Collapse.sign_apply,s.pointwise,Collapse.take_apply,Collapse.take_apply]
  change sign _ (B.height i.val) _=_
  rw [i.property]

lemma vertical_bottom (h : ℕ) (z : Sections h ι B.height)
    (e : z ∈ (s.V h).chain 0) : (s.V h).d z=0 := by
  apply B.restrict_ext h
  intro c
  rw [map_zero]
  let X := (B.sheet h c).stage.signedSlots (s.pieceWeight h c)
  change X.Q.d (B.restrict h c z)=0
  obtain ⟨v,b,d⟩ : B.restrict h c z ∈ X.Q.chain 0 := e c
  rw [←d]
  exact (X.diff 0 _ b).trans ((congrArg X.eval (X.bottom v b)).trans (map_zero _))

lemma diagonal_down {z : B.physicalArray} (a : z ∈ total B.height s.V (n+1)) :
    B.diagonalPart z ∈ total B.height s.V n := by
  have v (h : ℕ) (e : n<h) : Collapse.take B.height h (B.diagonalPart z)=0 := by
    have k := a.2 h
    rw [show n+1-h=0 by omega] at k
    rw [s.diagonal_restrict,s.vertical_bottom _ _ k,map_zero]
  refine ⟨fun u h => congrFun (v _ h) ⟨u,rfl⟩,fun h => ?_⟩
  by_cases e : n<h
  · rw [v h e];exact AddSubgroup.zero_mem _
  have k := a.2 h
  rw [show n+1-h=n-h+1 by omega] at k
  rw [s.diagonal_restrict]
  exact sign_mem _ ((s.V h).down _ _ k)

theorem total_down {z : B.physicalArray} (a : z ∈ total B.height s.V (n+1)) :
    s.totalStep g z ∈ total B.height s.V n := by
  let _ := Fintype.ofFinite (Color ι Q.d m)
  rw [totalStep,B.physical_sum]
  apply AddSubgroup.add_mem _ (s.diagonal_down a)
  exact sum_mem fun j _ => AddSubgroup.zsmul_mem _ (s.lane_down g j a) _

theorem layout (sq : ∀ z ∈ total B.height s.V (p+2), s.totalStep g (s.totalStep g z)=0) :
    Collapse.Layout B.height s.V p (s.totalStep g) :=
  Collapse.of_additive _ _ _ s.pointwise (fun _ => s.total_down g) sq (s.total_diagonal g)

end HaefligerThurston.Paths.Batch.Scale
