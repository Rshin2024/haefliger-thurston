import FullSlotPacketResult
import PathsScalePacket

/-!
# Every uniform screen uses the original spectral chart and compression

The vertical stage has finer collar resolution. The comparison is valid
at any proper weight dominated by the packet's compression level.
-/

noncomputable section
namespace HaefligerThurston.Fourier.Vertical.Screen
open Filter Real Smooth AffinePlot
open scoped Classical Topology ContDiff RealInnerProductSpace Diagram
open ThinArray ThinArray.Slit Slot Slot.Boxes Assembly
open Graph Graph.Color Paths

variable {ι J I : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {p : Bootstrap.Parameters} {Q : Tower.Round.Plan ι p} {τ : Tower.Trace Q J}
  {L : Tower.Levels τ.family} {t m r n b : ℕ} {R : Gauge.Rates}
  {P : Paths.Packet τ L t R m b I}
  (X : Screen P P.key) {a : Weight I} (d : Rates.Dominates P.low a.val)

lemma view : View X.stage P.chart where
  start i := (X.anchor i).symm
  reserve i := (X.reserve i).symm
  wall := by
    intro i j k h
    obtain ⟨l,e,he⟩ := retag_wall (σ:=X.name.tag) (k:=X.name.level) (j:=j) (l:=k) h
    change (j,l) ∈ X.name.walls at e
    rw [X.walls i] at e
    exact ⟨l,e,he⟩
  collar := by
    have e := X.name.gap_le
    unfold Slot.Boxes.width at e
    change Graph.band (finer Q.d X.name.level) ≤ Graph.band Q.d
    linarith
  axis i := (P.certified i).axis_mem

abbrev frame (_X : Screen P P.key) (d : Rates.Dominates P.low a.val) := P.frameAt d

def output (z : I → Sheets.Bundle ι) := View.output X.stage (P.frameAt d) z

lemma output_at (z : I → Sheets.Bundle ι) (i : I) :
    X.output d z i = Slot.Develop.read X.stage.anchor (P.compression i) (z i) := rfl

lemma size (h : P.Small) :
    Slot.Size (P.reweight d) Q.d (Paths.Packet.envelope ι Q.d t R) P.scale ι :=
  Slot.Size.high (K:=P.chart) P.gate P.stage h P.rapid

lemma selected_flags (i : I) (j : ι) (e : j ∈ X.stage.flags) :
    j ∈ (P.run i).flags (P.key i) := by
  rw [X.selected i] at e
  exact e

end HaefligerThurston.Fourier.Vertical.Screen
