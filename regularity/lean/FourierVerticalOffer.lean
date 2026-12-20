import FourierVerticalPlacement
import PathsOutputPacket
import PathsActor
/-!
# Uncompressed actor data on a packet of genuine events
-/
noncomputable section
namespace HaefligerThurston.Fourier.Vertical
open Filter Real Smooth AffinePlot AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff RealInnerProductSpace
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open ThinArray ThinArray.Slit Slot Slot.Boxes
variable {ι I : Type} [Fintype ι] {n r m k b : ℕ}
    {A B C : ℕ→ℝ} {d δ ε ρ : ℝ} {a : Weight I}

open HaefligerThurston.Paths
open scoped Diagram
variable {J : Type} [DecidableEq ι] [Nonempty ι]
    {p : Bootstrap.Parameters} {Q : Tower.Round.Plan ι p} {τ : Tower.Trace Q J}
    {L : Tower.Levels τ.family} {t l b' : ℕ} {R : Gauge.Rates}
    {P : Paths.Packet τ L t R l b' I}
    {u : ∀ i, (P.run i).Key} {k : I→Paths.Manual.Symbol ι}

def allowance (d : ℕ) := Slot.Boxes.width d / ((d:ℝ)+2)^2

def motion (g : I→Point r→Lifts ι) (i : I) (t : Point r) :=
  g i t * (g i (AffinePlot.last r))⁻¹

structure Offer (P : Paths.Packet τ L t R l b' I) (u : ∀ i, (P.run i).Key)
    (k : I→Paths.Manual.Symbol ι) (r : ℕ) (g : I→Point r→Lifts ι) : Prop where
  used : ∀ i, (u i,k i)∈((P.run i).events (P.key i)).support
  degree : ∀ i, (Paths.Manual.letters ι).degree (k i)=r
  small : ∀ i t, torusGauge (g i t) 1≤allowance Q.d
  smooth : ∀ n, ∃ C, ∀ i t, torusGauge (g i t) n ≤ C ∧ torusGauge (g i t)⁻¹ n ≤ C
  commutes : ∀ i t, Fourier.commutes ((P.label i).directions:Set (Space ι)) (action (g i t))
  finite : ∀ i, FiniteSlot.Valid (fun t => (motion g i t).val)
  variation : ThinArray.Extension P.witness (fun i t => AffinePlot.Sheets.displacement (motion g i t))


end HaefligerThurston.Fourier.Vertical
