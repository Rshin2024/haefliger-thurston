import FullSlotFire
import PathsPieces

/-!
# The compressed input has the required total grade and height-zero boundary
-/

noncomputable section
namespace HaefligerThurston.Paths.Batch
open Fourier Fourier.Tower Smooth Sheets Filter Assembly Wall
open Refinement Refinement.Tuples
open scoped Classical Diagram

variable {ι J I U : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {p : Bootstrap.Parameters} {Q : Round.Plan ι p} {τ : Trace Q J}
  {L : Tower.Levels τ.family} {t m r n b : ℕ} {R : Gauge.Rates}
  (B : Batch τ L t R m b I)

lemma compressedSeed_else {d : B.Station} (h : d ≠ B.root d.1) : B.compressedSeed d = 0 := by
  rw [compressedSeed,B.seed_else h,map_zero]

lemma compressedSeed_zero (d : B.Station) (h : 0 < B.height d) : B.compressedSeed d = 0 := by
  apply B.compressedSeed_else
  intro e
  have k := congrArg B.height e
  rw [B.root_height] at k
  exact h.ne' k

lemma compressedSeed_below : Collapse.Below B.height 0 B.compressedSeed :=
  B.compressedSeed_zero

lemma compressedSeed_put :
    Collapse.put B.height 0 (Collapse.take B.height 0 B.compressedSeed) = B.compressedSeed :=
  Collapse.restore _ B.compressedSeed_below

lemma compressedSeed_root (i : I) : B.compressedSeed (B.root i) =
    B.evaluateAt (B.root i) (Run.sourceValue (x:=B.input i)) := by
  rw [compressedSeed,B.seed_root]

lemma compressed_below : Collapse.Below B.height (Q.d+1) B.compressed :=
  fun d h => (h.not_ge (Run.member_eligible d.2.property).bound).elim

namespace Scale

variable {B} (s : B.Scale) (g : B.Good n) (hn : 0 < n)
include g hn

lemma compressed_piece (h : ℕ) (c : Vertical.Pattern ι Q.d) :
    B.restrict h c (Collapse.take B.height h B.compressed) ∈ (s.group h c).chain (Q.d+1-h) := by
  by_cases ne : Nonempty (B.Piece h c)
  · have e := B.selected_result (f:=B.index h c)
      (h:=(B.index_inj h c).tendsto_cofinite) (B.sheet h c)
      (s.take_fast (B.index h c) (B.index_inj h c).tendsto_cofinite) g hn
    have k : Q.d+1-h = Q.d+1-(B.sheet h c).name.height.val :=
      congrArg (fun x => Q.d+1-x) (B.piece_height h c ne.some)
    rw [k]
    exact e.1
  have he : B.restrict h c (Collapse.take B.height h B.compressed) = 0 :=
    funext (fun d => (ne ⟨d⟩).elim)
  rw [he]
  exact AddSubgroup.zero_mem _

theorem compressed_grade : B.compressed ∈ Collapse.total B.height s.V (Q.d+1) :=
  ⟨B.compressed_below,fun h c => s.compressed_piece g hn h c⟩

theorem compressed_leading :
    Collapse.Below B.height 0 (s.totalStep g B.compressed) := by
  rw [s.compressed_total g hn]
  exact B.compressedSeed_below

theorem compressed_at_zero :
    s.totalStep g B.compressed =
      Collapse.put B.height 0 (Collapse.take B.height 0 B.compressedSeed) :=
  (s.compressed_total g hn).trans B.compressedSeed_put.symm

end Scale
end HaefligerThurston.Paths.Batch
