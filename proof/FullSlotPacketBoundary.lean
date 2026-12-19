import FullSlotPacketProjected

/-!
# The signed total boundary after evaluating every station

No global finiteness of the carrier is used. Each destination has
finitely many incoming events, and one color has an injective source
and target. The actor at a color is used only on its nonempty lane.
-/

noncomputable section
namespace HaefligerThurston.Paths.Batch
open Fourier Fourier.Tower Fourier.Vertical Smooth Sheets Filter Assembly
open Refinement Refinement.Tuples
open scoped Classical Diagram

variable {ι J I U : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {p : Bootstrap.Parameters} {Q : Round.Plan ι p} {τ : Trace Q J}
  {L : Tower.Levels τ.family} {t m r n b : ℕ} {R : Gauge.Rates}
  {B : Batch τ L t R m b I}

abbrev compressedSeed (B : Batch τ L t R m b I) (q : B.Station) := B.evaluateAt q (B.seed q)

def compressedBoundary (B : Batch τ L t R m b I) (f : B.Event →
    Slot.Develop.chains ι →+ Slot.Develop.chains ι) (q : B.Station) :=
  sign _ (B.height q) ((Slot.Develop.localModel ι).d (B.compressed q)) +
    ∑ e ∈ B.incoming q, B.amount e • f e (B.compressed (B.src e))

theorem compressed_boundary (g : B.Good n) (hn : 0 < n)
    (f : B.Event → Slot.Develop.chains ι →+ Slot.Develop.chains ι)
    (h : ∀ e, B.evaluateAt (B.dst e) ((W ι).act ((Manual.letters ι).atom (B.symbol e))
      (B.value (B.src e))) = f e (B.compressed (B.src e))) :
    B.compressedBoundary f = B.compressedSeed := by
  funext q
  rw [compressedBoundary,compressed_d g hn,compressedFace,compressedSeed,←B.incoming_boundary q,
    map_add,sign_natural,map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro e he
  rw [fire,AddMonoidHom.smul_apply,map_zsmul,←show B.dst e = q from B.mem_incoming.mp he,h e]

namespace Scale

variable (s : B.Scale) (g : B.Good n) (j : Color ι Q.d m)

def laneActor [Nonempty (B.Lane j)] :
    Actor (s.startWeight j) (B.startScreen j).stage (B.finishScreen j).stage (degree j) :=
  (s.actual_actor j g).choose_spec.choose

lemma laneActor_placement [Nonempty (B.Lane j)] : (s.laneActor g j).Placement :=
  (s.actual_actor j g).choose_spec.choose_spec.2.2.2

theorem laneActor_equation [Nonempty (B.Lane j)] (hn : 0 < n) (i : B.Lane j) :
    B.evaluateAt (B.toLane j i) ((W ι).act ((Manual.letters ι).atom (B.laneSymbol j i))
      (B.value (B.fromLane j i))) =
      (s.laneActor g j).follow i (B.compressed (B.fromLane j i)) :=
  s.matched j (s.laneActor g j) g hn (s.actual_actor j g).choose_spec.choose_spec.1
    (s.actual_actor j g).choose_spec.choose_spec.2.1 i

def operate (e : B.Event) : Slot.Develop.chains ι →+ Slot.Develop.chains ι :=
  have : Nonempty (B.Lane (B.color e)) := ⟨⟨e,rfl⟩⟩
  (s.laneActor g (B.color e)).follow ⟨e,rfl⟩

lemma operate_lane [Nonempty (B.Lane j)] (i : B.Lane j) :
    s.operate g i.val = (s.laneActor g j).follow i := by
  obtain ⟨e,h⟩ := i
  subst j
  rfl

theorem physical_boundary (hn : 0 < n) :
    B.compressedBoundary (s.operate g) = B.compressedSeed := by
  apply compressed_boundary g hn
  intro e
  let i : B.Lane (B.color e) := ⟨e,rfl⟩
  have : Nonempty (B.Lane (B.color e)) := ⟨i⟩
  exact s.laneActor_equation g (B.color e) hn i

lemma lane_grade [Nonempty (B.Lane j)] (hn : 0 < n) :
    (s.laneActor g j).along (B.compressed ∘ B.fromLane j) ∈
      ((B.finishScreen j).stage.signedSlots (s.startWeight j)).Q.chain
        (degree j + (Q.d+1-(B.startScreen j).name.height.val)) :=
  (s.laneActor g j).along_signed (s.start_result j g hn).1

end Scale
end HaefligerThurston.Paths.Batch
