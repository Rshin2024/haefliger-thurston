import FourierVerticalPattern
/-!
# Every genuine event gives a physical inclusion paying the full retained-coordinate motion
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

variable {g : I→Point r→Lifts ι} {A₀ : Screen P P.key} {B₀ : Screen P u}
namespace Offer

variable (h : Offer P u k r g) (A₀ : Screen P P.key) (B₀ : Screen P u)
include h

lemma gain (i : I) : allowance Q.d ≤ A₀.stage.gap-B₀.stage.gap := by
  change _≤Slot.Boxes.width (finer _ A₀.name.level)-Slot.Boxes.width (finer _ B₀.name.level)
  apply width_gain _ (Nat.sub_le _ _)
  unfold Pattern.level
  rw [A₀.height i,B₀.height i]
  have a := ((P.certified i).moves (h.used i)).2.2.2
  have b := (P.certified i).bound
  omega

lemma smaller (i : I) : B₀.stage.reserved ⊆ A₀.stage.reserved := by
  rw [B₀.reserve i,A₀.reserve i]
  exact ((P.certified i).edge (h.used i)).smaller

lemma chart [Nonempty I] : Link A₀.stage B₀.stage := by
  let i : I := Classical.choice inferInstance
  have d := (P.certified i).edge (h.used i)
  have a : 0<allowance Q.d := div_pos (width_pos _) (by positivity)
  refine ⟨fun j => (P.certified j).event_subspace (h.used j),?_,h.smaller A₀ B₀ i,?_,?_,?_⟩
  · rw [B₀.selected i,A₀.selected i]
    exact fun _ e => (P.certified i).flags (h.used i) e
  · intro j e
    rw [B₀.anchor i,A₀.anchor i]
    rw [A₀.reserve i] at e
    exact congrArg (Graph.center Q.d) (d.fixed j e)
  · intro j l u
    obtain ⟨m,e,b⟩ := retag_wall (σ:=B₀.name.tag) (k:=B₀.name.level) (j:=j) (l:=l) u
    change (j,m)∈B₀.name.walls at e
    rw [B₀.walls i] at e
    have v : (j,m)∈A₀.name.walls := by rw [A₀.walls i];exact d.included e
    exact ⟨raised A₀.name.level m,⟨(j,m),v,rfl⟩,(center_raised _ _).trans b.symm⟩
  · exact sub_nonneg.mp (a.le.trans (h.gain A₀ B₀ i))

end Offer

lemma allowance_small (d : ℕ) : allowance d ≤ 1/8 := by
  apply (div_le_self (width_pos d).le (one_le_pow₀ (n:=2) (by linarith : (1:ℝ)≤d+2))).trans
  unfold Slot.Boxes.width;linarith [(Graph.spaced d).small]


end HaefligerThurston.Fourier.Vertical
