import DevelopmentEdge
import PathsPiecesMask

/-! Extending a vertical family by zero into a whole pattern,
then into all stations, gives the same value as one extension. -/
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

variable [Fintype (Pattern ι Q.d)]

lemma assembly_value (c : Pattern ι Q.d) (x : (s.group h c).H (n+1)) :
    s.valuation P e h ((s.assemble h c).map (n+1) x) = s.pieceValue P e h c x := by
  obtain ⟨z,rfl⟩ := (s.group h c).cls_surj _ x
  rw [Assembly.ChainMap.map_cls,s.valuation_at P e h c]
  · exact congrArg (s.pieceValue P e h c) (congrArg ((s.group h c).cls (n+1))
      (Subtype.ext (B.restrict_paste h c z.val)))
  exact fun _ k => B.paste_else _ _ _ _ k

omit [Fintype (Pattern ι Q.d)] in
lemma insert_value (c : Pattern ι Q.d) {w : ThinArray.Weight U}
    (f : Relabel w (s.pieceWeight h c))
    (x : ((Reindex.atIndex (B.sheet h c).stage f.slot).signedSlots w).Q.H (n+1)) :
    s.pieceValue P e h c ((insertFamily (B.sheet h c).stage f).map (n+1) x) =
      (((s.pieceRelabel h c).comp f).projected ℝ F).map (n+1)
        (Receipt.signed (P U) (Reindex.atIndex (B.sheet h c).stage f.slot) w e x) := by
  refine Eq.trans ?_ (Relabel.project_comp (D:=ℝ) (P:=F) (p:=n+1) (s.pieceRelabel h c) f
    (Receipt.signed (P U) (Reindex.atIndex (B.sheet h c).stage f.slot) w e x))
  exact congrArg (((s.pieceRelabel h c).projected ℝ F).map (n+1))
    (Reindex.natural_signed e (P _) (P _)
      (Z:=(B.sheet h c).stage) (Reindex.put_matches f (s:=f.slot) (t:=id) (fun _ => rfl)) x)

end HaefligerThurston.Paths.Batch.Scale
