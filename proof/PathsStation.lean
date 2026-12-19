import PathsOfferPlaced

/-!
# Coefficient and packet APIs on the fixed carrier

The input at an unused key is zero. It satisfies the same uniform
bounds as the original occupied slots. The chosen slower weight,
addresses and event directions continue to apply there.
-/

noncomputable section
namespace HaefligerThurston.Paths
open Fourier Fourier.Tower Smooth Sheets Filter Real
open Refinement Refinement.Tuples
open scoped Classical Diagram Topology

variable {ι J I U : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {b : Bootstrap.Parameters} {Q : Round.Plan ι b} {τ : Trace Q J}
  {L : Tower.Levels τ.family} {t m a r n : ℕ} {R : Gauge.Rates}
  {ν : J} {x : Normal (Actual ι)}

namespace Run
variable {Z : Run τ L ν t R m a x} {q : Z.Key}

lemma value_zero (Z : Run τ L ν t R m a x) (q : Z.Key) (h : q∉Z.carrier) : Z.value q=0 :=
  by_contra fun e => h (Active.inside (.inr e))

lemma value_marked (Z : Run τ L ν t R m a x) (q : Z.Key) :
    memberOf (Z.flags q) (Z.value q) := by
  by_cases e : Z.value q=0
  · rw [e];exact AddSubgroup.zero_mem (kernelAt _)
  exact Slot.kernel (Z:=Z) ⟨_,q,(Z.lift.used_iff _ _).mpr e⟩

lemma value_terms (Z : Run τ L ν t R m a x) (q : Z.Key) :
    Terms (Graph.Color.Saved Z.source.gate
      (Launch.depth (R:=Z.source.matrix) (Adjust.stepCost ι Q.d) q)
      (Z.level q) (Z.label q).walls (Q.d+1-Z.height q))
      (Launch.incidence ι Q.d m * Joint.size ι) (Z.value q) := by
  by_cases e : Z.value q=0
  · rw [e];exact Terms.empty
  let u : Z.Slot := ⟨Z.level q,q,(Z.lift.used_iff _ _).mpr e⟩
  have a := u.full_degree
  have d := List.length_pos_iff.mpr u.positives
  have b : Q.d+1-Z.height q = u.degree := by
    change Q.d+1-(u.key.1.length-1+(Manual.letters ι).wt u.key.2) = _
    omega
  rw [b];exact u.terms

lemma common_terms (Z : Run τ L ν t R m a x) (q : Z.Key) :
    Terms (Graph.Color.Saved Z.source.gate (Adjust.stepCost ι Q.d + Paths.reserve Q.d)
      (Z.level q) (Z.label q).walls (Q.d+1-Z.height q))
      (Launch.incidence ι Q.d m * Joint.size ι) (Z.value q) := by
  apply (Z.value_terms q).relax
  intro z h
  have d : Launch.depth (R:=Z.source.matrix) (Adjust.stepCost ι Q.d) q ≤
      Adjust.stepCost ι Q.d + Paths.reserve Q.d :=
    Manual.level_bound le_rfl _
  exact Graph.Color.Saved.less h Set.Subset.rfl d (Nat.add_le_add_left d _)

end Run

namespace Batch
variable (B : Batch τ L t R m a I)

def value (u : B.Station) := (B.run u.1).value u.2.val
def flags (u : B.Station) := (B.run u.1).flags u.2.val

lemma marked (u : B.Station) : memberOf (B.flags u) (B.value u) :=
  (B.run u.1).value_marked _

lemma terms (u : B.Station) :
    Terms (Graph.Color.Saved (B.packet.gate u) (Adjust.stepCost ι Q.d+Paths.reserve Q.d)
      (B.stage u) (B.packet.label u).walls (Q.d+1-B.height u))
      (Launch.incidence ι Q.d m * Joint.size ι) (B.value u) :=
  (B.run u.1).common_terms _

def select (g : U → B.Station) (h : Tendsto g cofinite cofinite) : Packet τ L t R m a U where
  outer i := B.outer (g i).1
  input i := B.input (g i).1
  run i := B.run (g i).1
  key i := (g i).2.val
  certified i := Run.member_eligible (g i).2.property
  proper := B.finite.comp h

def sourcePacket (e : U → B.Event) (h : Tendsto e cofinite cofinite) :=
  B.select (B.src ∘ e) (B.src_finite.comp h)

def targetPacket (e : U → B.Event) (h : Tendsto e cofinite cofinite) :=
  B.select (B.dst ∘ e) (B.dst_finite.comp h)

lemma selected_small {B : Batch τ L t R m a I} (a : B.Good n)
    (g : U → B.Station) (h : Tendsto g cofinite cofinite) :
    (B.select g h).Small := fun i => a.small (g i)

lemma directed (e : U → B.Event) (h : Tendsto e cofinite cofinite) :
    ∀ i, ((B.targetPacket e h).key i,B.symbol (e i)) ∈
      (((B.sourcePacket e h).run i).events ((B.sourcePacket e h).key i)).support :=
  fun i => (e i).2.property

theorem offer {B : Batch τ L t R m a I} (b : B.Good n)
    (e : U → B.Event) (h : Tendsto e cofinite cofinite)
    (a : ∀ i, B.gain (e i)=r) :
    ∃ g, Offer.Presents (B.sourcePacket e h) (B.targetPacket e h).key (B.symbol ∘ e) r g ∧
      Fourier.Vertical.Offer (B.sourcePacket e h) (B.targetPacket e h).key (B.symbol ∘ e) r g :=
  Offer.realize _ _ _ b.actors (B.directed e h) a

end Batch
end HaefligerThurston.Paths
