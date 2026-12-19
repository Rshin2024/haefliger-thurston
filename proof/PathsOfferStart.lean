import PathsOfferProgram
import AdjustPlaced

/-!
# Choosing the analytic budgets before placement

For any prescribed finite reserve, the actual ordinary startup yields
a processed tower whose entire carrier has the common compression and
actor bounds. The initial cycle and its explicit recovery data are
retained.
-/

noncomputable section
namespace HaefligerThurston.Paths
open Fourier Fourier.Tower Fourier.Graph Smooth Sheets Filter Real AffinePlot
open Refinement Refinement.Tuples
open scoped Classical Diagram Topology

variable {ι J I : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {b : Bootstrap.Parameters} {Q : Round.Plan ι b} {τ : Trace Q J}
  {L : Tower.Levels τ.family} {t m a r n : ℕ} {R : Gauge.Rates}

def budget (ι : Type) [Fintype ι] (p extra : ℕ) :=
  max (Adjust.stepCost ι p + Paths.reserve p + extra) (Offer.available p).choose

lemma budget_room (ι : Type) [Fintype ι] (p extra : ℕ) :
    Adjust.stepCost ι p + Paths.reserve p + extra ≤ budget ι p extra := le_max_left _ _

lemma budget_ready (ι : Type) [Fintype ι] (p extra : ℕ) :
    Offer.Ready p (budget ι p extra) := (Offer.available p).choose_spec _ (le_max_right _ _)

def screen (ι : Type) [Fintype ι] (p t : ℕ) (R : Gauge.Rates) :=
  min (Fourier.Slot.allowance ι p (Localize.envelope ι R p t))
    (Color.allowance ι R p t)

lemma screen_pos (ι : Type) [Fintype ι] (p t : ℕ) (R : Gauge.Rates) :
    0<screen ι p t R := lt_min (Fourier.Slot.positive _ _ (Localize.positive _ _ _ _))
      (Color.allowance_pos ..)

namespace Batch
variable (B : Batch τ L t R m a I)

structure Good (B : Batch τ L t R m a I) (extra : ℕ) : Prop where
  empty : τ.Empty
  room : Adjust.stepCost ι Q.d + Paths.reserve Q.d + extra ≤ t
  actors : Offer.Ready Q.d t
  starts : ∀ i, (B.run i).source.gate.scale 0 ≤ screen ι Q.d t R

lemma Good.small {B : Batch τ L t R m a I} {extra : ℕ} (h : B.Good extra) : B.packet.Small :=
  fun u => (h.starts u.1).trans (min_le_left _ _)

lemma Good.safe {B : Batch τ L t R m a I} {extra : ℕ} (h : B.Good extra) (i : I) :
    Color.Safe (B.run i).source.gate := by
  apply Color.safe
  rw [(B.run i).source.rates]
  exact (h.starts i).trans (min_le_right _ _)

end Batch

open AffinePlot.Stairs
variable {v : Pass.Solution (Prefix.Phase.standard ι)} {A : ℝ}
  {x : AffinePlot.Chain (Space ι) (n+1)}

def ordinaryBatch {w : Adjust.Witness v x A t R m (screen ι v.plan.d t R)}
    (y : Run w.sample.e.input.entry.trace w.sample.e.levels () t R w.sample.e.input.origin.m
      m w.sample.e.input.origin.x) :
    Batch w.sample.e.input.entry.trace w.sample.e.levels t R w.sample.e.input.origin.m m Unit where
  outer := id
  injective := Function.injective_id
  input _ := w.sample.e.input.origin.x
  run _ := y

theorem ordinary (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (n : ℕ) (h : n+1≤Fintype.card ι) (extra : ℕ) :
    ∃ (v : Pass.Solution (Prefix.Phase.standard ι)) (A : ℝ), v.plan.d=n+1 ∧
    ∀ x : AffinePlot.Chain (Space ι) (n+1), differential n x=0 →
    ∀ ε : ℝ, 0<ε →
    let t := budget ι v.plan.d extra
    ∃ (R : Gauge.Rates) (m : ℕ)
      (w : Adjust.Witness v x A t R m (screen ι v.plan.d t R))
      (B : Batch w.sample.e.input.entry.trace w.sample.e.levels t R w.sample.e.input.origin.m m Unit),
      R.small≤ε ∧ B.Good extra ∧ B.input ()=w.sample.e.input.origin.x := by
  obtain ⟨v,A,d,f⟩ := Adjust.ordinary ι n h
  refine ⟨v,A,d,fun x hx ε he => ?_⟩
  let t := budget ι v.plan.d extra
  have room : Adjust.stepCost ι v.plan.d+Paths.reserve v.plan.d ≤ t :=
    (Nat.le_add_right _ extra).trans (budget_room _ _ _)
  obtain ⟨R,m,a,g⟩ := f x hx t ((Nat.le_add_right _ _).trans room) ε he
  obtain ⟨w⟩ := g (screen ι v.plan.d t R) (screen_pos ..)
  obtain ⟨y⟩ := w.ready.positioned w.sample.e.levels room (d.le.trans h)
  let z : Run w.sample.e.input.entry.trace w.sample.e.levels () t R w.sample.e.input.origin.m
      m w.sample.e.input.origin.x := ⟨w.ready,room,d.le.trans h,y⟩
  exact ⟨R,m,w,ordinaryBatch (w:=w) z,a,⟨w.sample.e.empty,budget_room ..,budget_ready ..,
    fun _ => w.small⟩,rfl⟩

end HaefligerThurston.Paths
