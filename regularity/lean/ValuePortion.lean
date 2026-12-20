import ValuePartition

/-! At each pattern the initial value is the signed representative
of the corresponding slice of the original array. -/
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

open Placement.Linear (takeSet selected part includeSet)
open Fourier.Root (identified)

variable (g : B.Good r) (hr : 0 < r) (v : Q.d = n+1)
    (z : (slots s.rootWeight ℝ F).Q.cycles (n+1)) (c : Pattern ι Q.d)

def Represents :=
  ∀ i, B.compressedSeed (B.root i) = identified e i z.val

abbrev restriction := (takeSet s.rootWeight ℝ F (portion B c)).cyc (n+1) z

theorem initial_piece :
    ∃ x : ((s.rootStage c).signedSlots (Placement.Linear.selected s.rootWeight (portion B c))).Q.cycles (n+1),
      (∀ i, x.val i = identified e i (s.restriction z c).val) ∧
      Receipt.signed (P _) (s.rootStage c) (Placement.Linear.selected s.rootWeight (portion B c)) e
        (((s.rootStage c).signedSlots _).Q.cls (n+1) x) =
      (slots _ ℝ F).Q.cls (n+1) (s.restriction z c) := by
  cases isEmpty_or_nonempty (portion B c) with
  | inl a =>
    have h : s.restriction z c = 0 := Subtype.ext (funext fun i => isEmptyElim i)
    exact ⟨0,fun i => isEmptyElim i,by rw [h,map_zero,map_zero,map_zero]⟩
  | inr a => exact Root.fixed_value e (P _) (s.no_cuts c a.some) (s.unrestricted c) (s.restriction z c)

lemma initial_project (l : s.Represents e z)
    (x : ((s.rootStage c).signedSlots (Placement.Linear.selected s.rootWeight (portion B c))).Q.cycles (n+1))
    (hx : ∀ i, x.val i = identified e i (s.restriction z c).val) :
    (s.project 0 c).cyc (n+1) (s.initialCycle g hr v) =
    (insertFamily (B.sheet 0 c).stage (s.rootRelabel c)).cyc (n+1) x := by
  apply Subtype.ext
  change B.restrict 0 c (s.initialCycle g hr v).val = (insertFamily (B.sheet 0 c).stage (s.rootRelabel c)).f x.val
  rw [insertFamily_eq]
  funext d
  change B.compressedSeed d.val = _
  by_cases k : d ∈ Set.range (plant B c)
  · obtain ⟨i,rfl⟩ := k
    exact (l i.val).trans ((hx i).symm.trans ((s.rootRelabel c).zero_hit x.val i).symm)
  exact (B.compressedSeed_else (fun h => k (plant_range B c d h))).trans
    ((s.rootRelabel c).zero_miss x.val k).symm

end HaefligerThurston.Paths.Batch.Scale
