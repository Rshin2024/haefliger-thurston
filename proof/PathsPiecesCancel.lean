import PathsPiecesMask

/-! The full signed vertical valuation cancels on all height-one
lane sources. Only the image of each matched source slice is used. -/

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
open Placement.Linear (slots)
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  (P : ∀ U : Type, Receipt.Prior ι U F (n+1)) (e : Space ι ≃L[ℝ] ℝ × F)
variable [Fintype (Pattern ι Q.d)] (z : (s.V 1).cycles (n+1))

lemma mask_marked (S : Set B.Station) (a : S ⊆ B.markedEdges) :
    (s.maskFamily 1 (s.valuation P e 1) z).value S=0 := by
  rw [s.maskFamily_at,s.valuation_apply]
  apply Finset.sum_eq_zero
  intro c _
  by_cases b : c.flags.Nonempty
  · exact s.component_marked P e _ _ _ b
  apply s.component_zero
  funext u
  have h : B.flags u.val=[] := (B.flags_empty _).mp
    (by rw [u.property.2];exact Set.not_nonempty_iff_eq_empty.mp b)
  have y : u.val ∉ S := fun k => (a k).2 h
  change (s.sliceMask 1 S).f z.val (B.into 1 c u)=0
  rw [s.mask_at,ite_eq_right (show (B.into 1 c u).val∉S from y)]

theorem cancel_sources :
    (∑ j, signed j • s.valuation P e 1 ((s.V 1).cls (n+1)
      ((s.sliceMask 1 (Set.range (B.fromLane j))).cyc (n+1) z)))=0 := by
  have a := B.full_cancellation (s.maskFamily 1 (s.valuation P e 1) z) (s.mask_marked P e z)
  simp_rw [s.maskFamily_height,s.maskFamily_at] at a
  exact a

lemma valuation_assemble (h : ℕ) (c : Pattern ι Q.d) (v : (s.group h c).cycles (n+1)) :
    s.valuation P e h ((s.V h).cls (n+1) ((s.assemble h c).cyc (n+1) v))=
      s.pieceValue P e h c ((s.group h c).cls (n+1) v) := by
  have b : ∀ d : Slice B.height h, B.pattern d.val≠c →
      ((s.assemble h c).cyc (n+1) v).val d=0 := fun _ y => B.paste_else _ _ _ _ y
  rw [s.valuation_at P e _ _ _ b]
  exact congrArg _ (congrArg _ (Subtype.ext (B.restrict_paste h c v.val)))

lemma mask_value (j : Color ι Q.d m) (x : startRank j=1) :
    s.valuation P e 1 ((s.V 1).cls (n+1)
      ((s.sliceMask 1 (Set.range (B.fromLane j))).cyc (n+1) z)) =
    s.pieceValue P e 1 (startTag j)
      ((s.group 1 (startTag j)).cls (n+1)
        ((s.returnLane j x).cyc (n+1) ((s.readLane j x).cyc (n+1) z))) := by
  refine Eq.trans ?_ (s.valuation_assemble P e _ _ _)
  exact congrArg _ (congrArg _ (Subtype.ext (s.mask_lane 1 j x z.val)))

end HaefligerThurston.Paths.Batch.Scale
