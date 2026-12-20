import FullSlotPacketAction
import PathsBatchBoundary

/-!
# The exact action on each matched lane at the chosen assembly weight
-/

noncomputable section
namespace HaefligerThurston.Paths.Batch
open Fourier Fourier.Tower Fourier.Vertical Smooth Sheets Filter Assembly.Rates
open AffinePlot (Point)
open AffinePlot.Sheets (Lifts)
open Refinement.Tuples
open scoped Classical Diagram

variable {ι J I U : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {p : Bootstrap.Parameters} {Q : Round.Plan ι p} {τ : Trace Q J}
  {L : Tower.Levels τ.family} {t m r n b : ℕ} {R : Gauge.Rates}
  {B : Batch τ L t R m b I}

lemma compressed_d (g : B.Good n) (hn : 0 < n) (q : B.Station) :
    (Slot.Develop.localModel ι).d (B.compressed q) = B.compressedFace q := by
  let f := fun _ : Unit => q
  have h : Tendsto f cofinite cofinite :=
    (show Function.Injective f from fun _ _ _ => Subsingleton.elim _ _).tendsto_cofinite
  let Y := B.select f h
  let S : Screen Y Y.key := ⟨B.pattern q,Y.certified,fun _ => rfl⟩
  exact congrFun (B.selected_result (f:=f) (h:=h) S Y.dominates g hn).2 ()

namespace Scale

variable (s : B.Scale) (j : Color ι Q.d m)
  {g : B.Lane j → Point (degree j) → Lifts ι}
  (F : Actor (s.startWeight j) (B.startScreen j).stage (B.finishScreen j).stage (degree j))

theorem matched (a : B.Good n) (hn : 0 < n)
    (hg : Paths.Offer.Presents (B.startPacket j) (B.finishPacket j).key
      (B.laneSymbol j) (degree j) g)
    (hf : F.g = physical (B.startPacket j) (B.finishPacket j).key g)
    (i : B.Lane j) :
    B.evaluateAt (B.toLane j i) ((W ι).act ((Manual.letters ι).atom (B.laneSymbol j i))
      (B.value (B.fromLane j i))) = F.follow i (B.compressed (B.fromLane j i)) := by
  have e := Screen.follow_value (B.startScreen j) (s.source_fast j) F
    (selected_small a (B.fromLane j) (B.fromLane_inj j).tendsto_cofinite)
    (B.extra a hn) a.actors hg hf i
  rw [Screen.output_at,(B.startScreen j).anchor i,(B.finishScreen j).anchor i] at e
  exact e

theorem lane (a : B.Good n) (hn : 0 < n)
    (hg : Paths.Offer.Presents (B.startPacket j) (B.finishPacket j).key
      (B.laneSymbol j) (degree j) g)
    (hf : F.g = physical (B.startPacket j) (B.finishPacket j).key g)
    (i : B.Lane j) :
    B.evaluateAt (B.toLane j i) (B.laneMap j B.value (B.toLane j i)) =
      signed j • F.follow i (B.compressed (B.fromLane j i)) := by
  rw [B.lane_apply,map_zsmul,s.matched j F a hn hg hf i]

theorem lane_exists [Nonempty (B.Lane j)] (a : B.Good n) (hn : 0 < n) :
    ∃ (g : B.Lane j → Point (degree j) → Lifts ι)
      (F : Actor (s.startWeight j) (B.startScreen j).stage (B.finishScreen j).stage (degree j)),
      Paths.Offer.Presents (B.startPacket j) (B.finishPacket j).key (B.laneSymbol j) (degree j) g ∧
      F.g = physical (B.startPacket j) (B.finishPacket j).key g ∧
      F.L = ratioOf (B.startPacket j) (B.finishPacket j).key ∧ F.Placement ∧
      ∀ i : B.Lane j, B.evaluateAt (B.toLane j i) (B.laneMap j B.value (B.toLane j i)) =
        signed j • F.follow i (B.compressed (B.fromLane j i)) := by
  obtain ⟨g,F,hg,hf,e,p⟩ := s.actual_actor j a
  exact ⟨g,F,hg,hf,e,p,s.lane j F a hn hg hf⟩

end Scale
end HaefligerThurston.Paths.Batch
