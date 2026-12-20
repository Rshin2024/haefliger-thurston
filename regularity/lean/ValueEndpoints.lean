import ValueExtension

/-! The two endpoints of a lane use exactly the same weight on
that lane. Only their extensions to the whole family differ. -/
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

variable [Fintype (Pattern ι Q.d)] (j : Color ι Q.d m)

lemma return_value (v : startRank j=h) (x : (s.sourceGroup j).H (n+1)) :
    s.valuation P e h ((s.returnMap j v).map (n+1) x) =
      ((s.inLane j).projected ℝ F).map (n+1)
        (Receipt.signed (P _) (B.startScreen j).stage (s.startWeight j) e x) := by
  rw [returnMap,Assembly.ChainMap.comp_map,s.assembly_value]
  exact s.insert_value P e (startTag j) (s.sourceRelabel j v) x

lemma write_value (v : finishRank j=k) (x : (s.targetGroup j).H (n+1)) :
    s.valuation P e k ((s.writeMap j v).map (n+1) x) =
      ((s.outLane j).projected ℝ F).map (n+1)
        (Receipt.signed (P _) (B.finishScreen j).stage (s.startWeight j) e x) := by
  rw [writeMap,Assembly.ChainMap.comp_map,s.assembly_value]
  exact s.insert_value P e (finishTag j) (s.targetRelabel j v) x

lemma source_value (v : startRank j=h) (x : (s.V h).cycles (n+1)) :
    s.valuation P e h ((s.sliceMask h (Set.range (B.fromLane j))).map (n+1)
      ((s.V h).cls (n+1) x)) =
      ((s.inLane j).projected ℝ F).map (n+1)
        (Receipt.signed (P _) (B.startScreen j).stage (s.startWeight j) e
          ((s.readLane j v).map (n+1) ((s.V h).cls (n+1) x))) := by
  refine Eq.trans ?_ (s.return_value P e j v ((s.readLane j v).map (n+1) ((s.V h).cls (n+1) x)))
  simp only [Assembly.ChainMap.map_cls]
  exact congrArg (s.valuation P e h) (congrArg ((s.V h).cls (n+1))
    (Subtype.ext (s.mask_lane _ _ v x.val)))

end HaefligerThurston.Paths.Batch.Scale
