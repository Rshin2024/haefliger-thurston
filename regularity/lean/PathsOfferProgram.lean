import PathsOfferPacket
import FourierVerticalActor

/-! Genuine physical actors on any family of events with common
source and target screen patterns. -/

noncomputable section
namespace HaefligerThurston.Paths.Offer
open Fourier Fourier.Tower Fourier.Vertical Smooth AffinePlot AffinePlot.Sheets
open scoped Classical Diagram

variable {ι J I : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {b : Bootstrap.Parameters} {Q : Round.Plan ι b} {τ : Trace Q J}
  {L : Tower.Levels τ.family} {t m a r : ℕ} {R : Gauge.Rates}
  (P : Packet τ L t R m a I) (u : ∀ i, (P.run i).Key)
  (k : I → Manual.Symbol ι)

theorem physical_actor [Nonempty I] (h : Ready Q.d t)
    (used : ∀ i, (u i,k i)∈((P.run i).events (P.key i)).support)
    (degree : ∀ i, (Manual.letters ι).degree (k i)=r)
    (A : Screen P P.key) (B : Screen P u) :
    ∃ (g : I → Point r → Lifts ι)
      (f : Actor P.weight A.stage B.stage r),
      Presents P u k r g ∧ f.g=physical P u g ∧ f.L=ratioOf P u ∧ f.Placement := by
  obtain ⟨g,b,w⟩ := realize P u k h used degree
  exact ⟨g,w.actor A B,b,rfl,rfl,w.placement A B⟩

end HaefligerThurston.Paths.Offer
