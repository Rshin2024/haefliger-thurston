import ValuePortion

/-! The complete root class at the station weight. -/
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

lemma identify_part (l : s.Represents e z) :
    s.component P e 0 c ((s.V 0).cls (n+1) (s.initialCycle g hr v)) =
      (s.rootSend.projected ℝ F).map (n+1)
        (((includeSet s.rootWeight (portion B c)).projected ℝ F).map (n+1)
          ((slots _ ℝ F).Q.cls (n+1) (s.restriction z c))) := by
  obtain ⟨x,hx,px⟩ := s.initial_piece P e z c
  rw [component,AddMonoidHom.comp_apply,Assembly.ChainMap.map_cls,
    s.initial_project e g hr v z c l x hx]
  refine (s.insert_value P e c (s.rootRelabel c) (((s.rootStage c).signedSlots
    (Placement.Linear.selected s.rootWeight (portion B c))).Q.cls (n+1) x)).trans ?_
  refine Eq.trans (congrArg ((((s.pieceRelabel 0 c).comp (s.rootRelabel c)).projected ℝ F).map (n+1)) px) ?_
  exact (Relabel.project_comp (p:=n+1) (D:=ℝ) (P:=F) s.rootSend
    (includeSet s.rootWeight (portion B c)) ((slots _ ℝ F).Q.cls (n+1) (s.restriction z c))).symm

theorem identified_root [Fintype (Pattern ι Q.d)] (l : s.Represents e z) :
    s.valuation P e 0 ((s.V 0).cls (n+1) (s.initialCycle g hr v)) =
      (s.rootSend.projected ℝ F).map (n+1) ((slots s.rootWeight ℝ F).Q.cls (n+1) z) := by
  rw [s.valuation_apply]
  have p := congrArg ((s.rootSend.projected ℝ F).map (n+1))
    (Placement.Linear.partition (rootTag B) ((slots s.rootWeight ℝ F).Q.cls (n+1) z))
  refine Eq.trans ?_ p
  unfold rootWeight
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro u _
  exact s.identify_part P e g hr v z u l

include P g hr v in
theorem root_zero {G : Type} [AddCommGroup G] {f : (slots s.weight ℝ F).Q.H (n+1) →+ G}
    (l : s.Represents e z) (d : s.Balanced f) :
    f ((s.rootSend.projected ℝ F).map (n+1) ((slots s.rootWeight ℝ F).Q.cls (n+1) z))=0 := by
  let _ := Fintype.ofFinite (Pattern ι Q.d)
  rw [←s.identified_root P e g hr v z l]
  exact s.initial_zero P e g hr v d

end HaefligerThurston.Paths.Batch.Scale
