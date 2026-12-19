import PathsEventsRecords
import PathsOutputGeometry

/-!
# Actual single-letter events on a corrected tower

Eligibility is defined without reference to the support of the
original vertical array. It is preserved by every surviving event.
In particular labels introduced by subsequent horizontal reduction
still have the required geometric and actor witnesses.
-/

noncomputable section
namespace HaefligerThurston.Paths.Run
open Wall Refinement Refinement.Tuples Fourier Fourier.Tower Smooth Sheets Assembly.Frame
open Finsupp (single singleAddHom)
open scoped Classical Diagram

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {b : Bootstrap.Parameters} {Q : Round.Plan ι b} {τ : Trace Q J}
  {L : Tower.Levels τ.family} {ν : J} {t m a : ℕ} {R : Gauge.Rates}
  {x : Normal (Actual ι)} (Z : Run τ L ν t R m a x)

def book := Launch.book Z.source.chart Z.source.flags

def motion := Z.book.motion Z.source.gate

def events (q : Z.Key) := Events.labels (Manual.letters ι) Z.visible q

def price (ι : Type) [Fintype ι] (N : ℕ) := Events.fee (N+1) (Manual.price ι N)

structure Eligible (q : Z.Key) : Prop where
  live : Events.live Z.visible q
  bound : Z.height q ≤ Q.d+1
  permit : Z.book.permit q.2.1.owner
  route : Z.motion.flies Vertex.owner q.2
  witness : (Manual.letters ι).witness (Launch.matrix Z.source.chart)
    ((Adjust.levels τ L ν).levels Z.source.matrix.stage)
    (Launch.space Z.source.chart) (Q.d+1) (vertices q.2)

lemma action (q : Z.Key) (z : Bundle ι) :
    (W ι).run Z.matrix (single q z) =
      single q (sign _ (Z.height q) ((W ι).d z)) +
        ∑ v ∈ (Z.events q).support, Z.events q v •
          single v.1 ((W ι).act ((Manual.letters ι).atom v.2) z) :=
  Events.events _ _ _ _ _

variable {Z} {q u : Z.Key} {k : Manual.Symbol ι}

lemma Slot.eligible (v : Z.Slot) : Z.Eligible v.key := by
  refine ⟨⟨v.positives,v.valid.legal.1,v.valid.legal.2.1⟩,?_,v.valid.permit,v.valid.route,
    v.valid.legal.2.2⟩
  have e := v.full_degree
  have b := List.length_pos_iff.mpr v.positives
  change v.key.1.length-1+(Manual.letters ι).wt v.key.2 ≤ _
  omega

lemma Eligible.count (e : Z.Eligible q) : (Z.events q).support.card ≤ price ι Q.d :=
  Events.count e.route e.bound _

lemma Eligible.multiplicity (e : Z.Eligible q) (v : Z.Key × Manual.Symbol ι) :
    (Z.events q v).natAbs ≤ price ι Q.d := Events.multiplicity e.route e.bound _ _

lemma Eligible.moves (e : Z.Eligible q) (g : (u,k)∈(Z.events q).support) :
    Events.reaches Z.visible q u ∧
      Z.motion.flies Vertex.owner u.2 ∧
      Z.book.Word Z.source.gate (Launch.owner q) (Launch.owner u)
        ((Manual.letters ι).degree k) ((Manual.letters ι).atom k) ∧
      Z.height u + (Manual.letters ι).degree k + 1 = Z.height q :=
  Events.carries _ _ Z.visible e.route e.bound (Events.labels_mem.mp g)

lemma Eligible.next (e : Z.Eligible q) (g : (u,k)∈(Z.events q).support) : Z.Eligible u := by
  obtain ⟨s,b,r,t⟩ := e.moves g
  obtain ⟨_,w,_⟩ := r
  have a := e.bound
  exact ⟨s.1,by omega,w.permit e.permit,b,
    ((Manual.letters ι).witness_domain (Launch.frame_data Z.source.chart (Adjust.levels τ L ν)
      Z.dimension) _).inherits s.2.2 e.witness⟩

lemma Eligible.near (e : Z.Eligible q) (g : (u,k)∈(Z.events q).support) :
    Near Q.d (Z.level q) (Z.level u) := by
  obtain ⟨_,_,⟨_,w,_⟩,_⟩ := e.moves g
  exact w.range.widen w.charge

lemma Eligible.retained (e : Z.Eligible q) (g : (u,k)∈(Z.events q).support) :
    u.1.Sublist q.1 := (e.moves g).1.2.1

lemma Eligible.flags (e : Z.Eligible q) (g : (u,k)∈(Z.events q).support) :
    Z.source.flags (Launch.owner u) ⊆ Z.source.flags (Launch.owner q) := by
  obtain ⟨_,_,⟨_,w,_⟩,_⟩ := e.moves g
  exact w.hide

lemma Eligible.edge (e : Z.Eligible q) (g : (u,k)∈(Z.events q).support) :
    (Z.source.chart.label (Launch.owner q)).Edge (Z.source.chart.label (Launch.owner u)) := by
  obtain ⟨_,_,⟨_,w,_⟩,_⟩ := e.moves g
  exact w.edge

lemma Eligible.placed (e : Z.Eligible q) {y : Z.Site} (h : y∈vertices q.2) :
    Launch.space Z.source.chart y.owner = (Z.source.chart.label y.owner).directions :=
  ite_eq_left (Motion.permitted e.route e.permit (Z.book.edge_permit Z.source.gate) y h)

end HaefligerThurston.Paths.Run
