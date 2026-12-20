import FourierRootInput
import PlaceInitialOne
import FourierVerticalStation
import FullSlotPacketBatch
/-!
# Root geometry and the exact pointwise input formula for every chart
-/
noncomputable section
namespace HaefligerThurston.Fourier.Root
open Filter Real Smooth AffinePlot AffinePlot.Sheets Prefix.Phase
open AffinePlot.Stairs
open scoped Classical Topology ContDiff RealInnerProductSpace Diagram
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Tower.Light (inclusion)
variable {ι I J : Type} [Fintype ι] {n r m k b p : ℕ}
    {A W T δ : ℝ}

end HaefligerThurston.Fourier.Root

namespace HaefligerThurston.Paths.Batch
open Fourier Fourier.Tower Fourier.Vertical Smooth Sheets Filter Real
open AffinePlot AffinePlot.Stairs AffinePlot.Sheets
open Placement.Linear (ordinary linearMap)
open Placement.Linear.Initial (homothety)
open Refinement Refinement.Tuples
open scoped Classical Diagram ContDiff

variable {ι I J U : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {p : Bootstrap.Parameters} {Q : Tower.Round.Plan ι p} {τ : Tower.Trace Q J}
  {L : Tower.Levels τ.family} {t m r n b : ℕ} {R : Gauge.Rates}
  (B : Batch τ L t R m b I)

lemma root_anchor (i : I) :
    Graph.Color.first (B.packet.label (B.root i))=Fourier.Root.primary ι := by
  funext j
  change Graph.center Q.d (((B.run i).label (B.run i).start).first j)=-(1/2:ℝ)
  rw [(B.run i).start_first,Graph.half]

lemma root_compression (i : I) :
    B.packet.compression (B.root i)=homothety (Space ι) (-(L.ρ (Tower.start (B.outer i)):ℝ)) :=
  ContinuousLinearEquiv.ext (funext ((B.run i).start_apply))

lemma root_reserve (i : I) : (B.packet.label (B.root i)).reserved=∅ := by
  let s := (B.run i).source
  have h := s.chart.budget s.matrix.root
  rw [s.matrix.bottom,Localize.Label.budget] at h
  change (s.chart.label s.matrix.root).reserved=∅
  exact Finset.card_eq_zero.mp (by omega)

lemma root_axes (i : I) : B.packet.axisSpace (B.root i)=⊤ := by
  let s := (B.run i).source
  exact (Spectrum.block_eq (x:=(B.run i).origin) (i:=s.matrix.root) (V:=Launch.space s.chart)
    rfl).trans (B.run i).start_full

lemma root_value (i : I) :
    B.evaluateAt (B.root i) (B.seed (B.root i)) =
    Fourier.Root.readBar (homothety (Space ι) (-(L.ρ (Tower.start (B.outer i)):ℝ)))
      ((translations _).q (B.input i)) := by
  rw [evaluateAt,B.seed_root,root_anchor,root_compression]
  rfl

lemma root_absent {q : B.Station} (h : q≠B.root q.1) : B.evaluateAt q (B.seed q)=0 := by
  rw [seed_else _ h,map_zero]

lemma root_empty (i : I) : (B.singletonStage (B.root i)).reserved=∅ := by
  rw [singleton_reserve,root_reserve];simp

lemma root_space (i : I) (j : Unit) : (B.singletonStage (B.root i)).axes j=⊤ := B.root_axes i

lemma root_silent (i : I) : IsEmpty (B.singletonStage (B.root i)).selectedAxis := by
  refine ⟨fun j => ?_⟩
  have e := (B.singletonStage (B.root i)).selected j.property
  change j.val∈(B.singletonStage (B.root i)).reserved at e
  rw [root_empty] at e
  exact e

lemma root_ordinary (i : I) (hn : 0<n) {A W T : ℝ}
    (e : PlacedCycle (Light.inclusion ι) n r A W T ((translations _).q (B.input i))) :
    B.evaluateAt (B.root i) (B.seed (B.root i)) =
      Fourier.Root.readAt (homothety (Space ι) (-(L.ρ (Tower.start (B.outer i)):ℝ)))
        (Fourier.Root.reduced (liftBar n (Stairs.send (Stairs.undo (Light.inclusion ι))
          ((translations _).q (B.input i))))) :=
  (B.root_value i).trans (Fourier.Root.placed_cycle _ hn e)

end HaefligerThurston.Paths.Batch

namespace HaefligerThurston.Fourier.Root

end HaefligerThurston.Fourier.Root
