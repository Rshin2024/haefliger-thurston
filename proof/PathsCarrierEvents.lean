import PathsCarrierAddress

/-!
# Families of restricted actor columns on the fixed carrier

An event is an initial station and one target-letter pair in its
normalized row. Source and target retain a common positioned address.
Both endpoint maps are finite-to-one, with a uniform bound.
-/

noncomputable section
namespace HaefligerThurston.Paths.Batch
open Fourier Fourier.Tower Smooth Sheets Filter Real Assembly.Rates
open Refinement Refinement.Tuples
open scoped Classical Diagram

variable {ι J I : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {b : Bootstrap.Parameters} {Q : Round.Plan ι b} {τ : Trace Q J}
  {L : Tower.Levels τ.family} {t m a : ℕ} {R : Gauge.Rates}
  (B : Batch τ L t R m a I)

def row (u : B.Station) := (B.run u.1).events u.2.val
abbrev Event := Σ u, ↥(B.row u).support
def src (e : B.Event) : B.Station := e.1
def dst (e : B.Event) : B.Station :=
  ⟨e.1.1,e.2.val.1,Run.closed e.1.2.property e.2.property⟩

def amount (e : B.Event) := B.row e.1 e.2.val
def symbol (e : B.Event) : Manual.Symbol ι := e.2.val.2
def gain (e : B.Event) := (Manual.letters ι).degree (B.symbol e)
def height (u : B.Station) := (B.run u.1).height u.2.val

lemma at_row (u : B.Station) : (B.row u).support.card ≤ Run.price ι Q.d :=
  (Run.member_eligible u.2.property).count

lemma amount_nonzero (e : B.Event) : B.amount e ≠ 0 := Finsupp.mem_support_iff.mp e.2.property

lemma amount_bound (e : B.Event) : (B.amount e).natAbs ≤ Run.price ι Q.d :=
  (Run.member_eligible e.1.2.property).multiplicity _

lemma gain_eq (e : B.Event) :
    B.height (B.dst e) + B.gain e + 1 = B.height (B.src e) :=
  ((Run.member_eligible e.1.2.property).moves e.2.property).2.2.2

lemma retained (e : B.Event) (p : B.Place) (h : B.touches (B.dst e) p) :
    B.touches (B.src e) p :=
  ⟨h.1,((Run.member_eligible e.1.2.property).retained e.2.property).subset h.2⟩

def outgoing (u : B.Station) : Finset B.Event :=
  (B.row u).support.attach.image (Sigma.mk u)

lemma from_source (e : B.Event) : e ∈ B.outgoing (B.src e) :=
  Finset.mem_image.mpr ⟨e.2,Finset.mem_attach _ _,rfl⟩

lemma outgoing_size (u : B.Station) : (B.outgoing u).card ≤ Run.price ι Q.d :=
  Finset.card_image_le.trans (by rw [Finset.card_attach];exact B.at_row _)

theorem source_count :
    Assembly.Incidence (fun e p => B.touches (B.src e) p) Set.univ
      (Run.multiplicity ι Q.d m * Run.price ι Q.d) := by
  apply B.local_incidence.expand B.src (fun _ _ => trivial)
  · exact fun u => ⟨_,B.outgoing_size u,fun e _ h => h ▸ B.from_source e⟩
  intro e _ p h;exact h

theorem target_count :
    Assembly.Incidence (fun e p => B.touches (B.dst e) p) Set.univ
      (Run.multiplicity ι Q.d m * Run.price ι Q.d) := by
  intro p
  obtain ⟨s,b,h⟩ := B.source_count p
  exact ⟨s,b,fun e r t => h e r (B.retained e p t)⟩

lemma src_finite : Tendsto B.src cofinite cofinite := by
  apply Tendsto.cofinite_of_finite_preimage_singleton
  intro u
  apply (B.outgoing u).finite_toSet.subset
  rintro e (h : B.src e=u);exact h ▸ B.from_source e

lemma dst_finite : Tendsto B.dst cofinite cofinite := by
  apply Tendsto.cofinite_of_finite_preimage_singleton
  intro u
  have a := B.target_count.finite_at B.dst B.first (fun _ _ => B.touches_first _) u
  exact a.subset (fun e h => ⟨trivial,h⟩)

lemma near (e : B.Event) : Near Q.d (B.stage (B.src e)) (B.stage (B.dst e)) :=
  (Run.member_eligible e.1.2.property).near e.2.property

lemma costs (e : B.Event) :
    B.packet.weight.val (B.src e) ≤ Weight.factor b^Q.d * B.packet.weight.val (B.dst e) ∧
    B.packet.weight.val (B.dst e) ≤ Weight.factor b^Q.d * B.packet.weight.val (B.src e) :=
  ⟨Weight.relate L (B.near e).1,Weight.relate L (B.near e).2⟩

theorem word (e : B.Event) :
    (B.run e.1.1).book.Word (B.run e.1.1).source.gate
      (Launch.owner e.1.2.val) (Launch.owner e.2.val.1)
      (B.gain e) ((Manual.letters ι).atom (B.symbol e)) :=
  ((Run.member_eligible e.1.2.property).moves e.2.property).2.2.1

end HaefligerThurston.Paths.Batch
