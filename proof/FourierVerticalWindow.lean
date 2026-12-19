import FourierVerticalStation
/-!
# Moving an arbitrary executed term to a common final chart on a two-step path
-/
noncomputable section
namespace HaefligerThurston.Fourier.Vertical
open Filter Real Smooth AffinePlot AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff RealInnerProductSpace
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open ThinArray ThinArray.Slit Slot Slot.Boxes
variable {ι I : Type} [Fintype ι] {n r m k b : ℕ}
    {A B C : ℕ→ℝ} {d δ ε ρ : ℝ} {a : Weight I}

end HaefligerThurston.Fourier.Vertical

namespace HaefligerThurston.Paths.Batch
open Fourier Fourier.Tower Smooth Sheets Filter Assembly
open Fourier.Vertical
open Receipt.Reindex (atIndex)
open Refinement Refinement.Tuples
open scoped Classical Diagram

variable {ι J I U : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {b : Bootstrap.Parameters} {Q : Round.Plan ι b} {τ : Trace Q J}
  {L : Tower.Levels τ.family} {t m a r n : ℕ} {R : Gauge.Rates}
  (B : Batch τ L t R m a I)

open AffinePlot

variable (j : Color ι Q.d m) (i : B.Lane j) (e : B.Event)
    (h : B.toLane j i=B.src e)
include h

lemma continuation :
    Link (atIndex (B.finishScreen j).stage (fun _ : Unit => i)) (B.singletonStage (B.dst e)) := by
  rw [B.to_stage,h]
  exact B.singleton_link e

lemma onwards : Next (B.finishScreen j).stage (B.singletonStage (B.dst e)) :=
  Next.after (B.continuation j i e h)

lemma uniform_deck {l : ℕ} {w : ThinArray.Weight (B.Lane j)}
    (u : Actor w (B.startScreen j).stage (B.finishScreen j).stage r)
    {x : FinPlot ι n} (k : Fits (B.startScreen j).stage x)
    (v : Fin (l+1)→Point r) (s : Fin (l+1)→Point n) :
    changePlotAt (Graph.Color.first (B.packet.label (B.src e)))
      (Graph.Color.first (B.packet.label (B.dst e))) (u.execute i k v s)=
      u.applyTo i v ((changePlotAt (Graph.Color.first (B.packet.label (B.fromLane j i)))
        (Graph.Color.first (B.packet.label (B.dst e))) x).pull s) := by
  have q := u.changeAcross i (B.onwards j i e h) k v s
  have p : (B.finishScreen j).stage.anchor =
      Graph.Color.first (B.packet.label (B.src e)) := by
    rw [←h]
    exact (B.finishScreen j).anchor i
  rw [B.singleton_anchor,p,(B.startScreen j).anchor i] at q
  exact q

end HaefligerThurston.Paths.Batch
namespace HaefligerThurston.Fourier.Vertical


end HaefligerThurston.Fourier.Vertical
