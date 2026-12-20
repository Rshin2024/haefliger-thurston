import PathsCarrierBound

/-!
# Families of fixed horizontal carriers

The outer selector is injective. It can select a tail or a single
tower. The total type of admissible slots is a sigma type so each
outer member retains its actual index type.
-/

noncomputable section
namespace HaefligerThurston.Paths
open Fourier Fourier.Tower Smooth Sheets Filter Real
open Refinement Refinement.Tuples
open scoped Classical Diagram

variable {ι J I : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {b : Bootstrap.Parameters} {Q : Round.Plan ι b} {τ : Trace Q J}
  {L : Tower.Levels τ.family} {t m a : ℕ} {R : Gauge.Rates}

structure Batch (τ : Trace Q J) (L : Tower.Levels τ.family)
    (t : ℕ) (R : Gauge.Rates) (m a : ℕ) (I : Type) where
  outer : I → J
  injective : Function.Injective outer
  input : I → Normal (Actual ι)
  run : ∀ i, Run τ L (outer i) t R m a (input i)

namespace Batch

variable (B : Batch τ L t R m a I)

abbrev Station := Σ i, ↥(B.run i).carrier

def stage (u : B.Station) := (B.run u.1).level u.2.val
def coord (u : B.Station) : Row J := (B.outer u.1,B.stage u)
def use (u : B.Station) (p : I × Pos.Address) := u.1=p.1 ∧ p.2∈u.2.val.1

def atStage (i : I) (k : ℕ) : Finset B.Station :=
  ((B.run i).stageSet k).attach.image fun q => ⟨i,q.val,((B.run i).stageSet_mem.mp q.property).1⟩

lemma atStage_card (i : I) (k : ℕ) :
    (B.atStage i k).card ≤ Run.expense τ L m a (B.outer i) k :=
  Finset.card_image_le.trans (by rw [Finset.card_attach];exact (B.run i).stage_bound k)

lemma atStage_mem (u : B.Station) : u∈B.atStage u.1 (B.stage u) := by
  obtain ⟨i,q,hq⟩ := u
  apply Finset.mem_image.mpr
  exact ⟨⟨q,(B.run i).stageSet_mem.mpr ⟨hq,rfl⟩⟩,Finset.mem_attach _ _,rfl⟩

lemma atStage_of_eq {u : B.Station} {i : I} {k : ℕ} (h : B.coord u=(B.outer i,k)) :
    u∈B.atStage i k := by
  have e := B.injective (Prod.mk.inj h).1
  rw [← e,← (Prod.mk.inj h).2]
  exact B.atStage_mem _

lemma finite : Tendsto B.coord cofinite cofinite := by
  apply Tendsto.cofinite_of_finite_preimage_singleton
  intro q
  by_cases e : ∃ i, B.outer i=q.1
  · obtain ⟨i,h⟩ := e
    apply (B.atStage i q.2).finite_toSet.subset
    rintro u (a : B.coord u=q)
    apply B.atStage_of_eq
    rw [h,a]
  apply Set.finite_empty.subset
  rintro u (a : B.coord u=q)
  exact False.elim (e ⟨u.1,congrArg Prod.fst a⟩)

lemma fiber_bound (s : Finset B.Station) (q : Row J) (e : ∀ u∈s, B.coord u=q) :
    s.card ≤ Run.expense τ L m a q.1 q.2 := by
  rcases s.eq_empty_or_nonempty with rfl|u
  · simp
  obtain ⟨x,hx⟩ := u
  have f := e x hx
  suffices s ⊆ B.atStage x.1 q.2 by
    exact (Finset.card_le_card this).trans ((B.atStage_card _ _).trans_eq
      (congrArg (fun i => Run.expense τ L m a i q.2) (congrArg Prod.fst f)))
  intro y hy
  apply B.atStage_of_eq
  rw [e y hy,show B.outer x.1=q.1 from congrArg Prod.fst f]

def packet : Packet τ L t R m a B.Station where
  outer x := B.outer x.1
  input x := B.input x.1
  run x := B.run x.1
  key x := x.2.val
  certified x := Run.member_eligible x.2.property
  proper := B.finite

def atAddress (i : I) (s : Finset (B.run i).Key) : Finset B.Station :=
  (s.filter (· ∈ (B.run i).carrier)).attach.image fun q =>
    ⟨i,q.val,(Finset.mem_filter.mp q.property).2⟩

theorem incidence : Assembly.Incidence B.use Set.univ (Run.multiplicity ι Q.d m) := by
  rintro ⟨i,p⟩
  obtain ⟨s,a,h⟩ := (B.run i).bounded_incidence p
  refine ⟨B.atAddress i s,?_,?_⟩
  · exact Finset.card_image_le.trans
      (by rw [Finset.card_attach];exact (Finset.card_filter_le ..).trans a)
  rintro ⟨j,q,e⟩ _ ⟨b,y⟩
  change j=i at b
  subst j
  apply Finset.mem_image.mpr
  exact ⟨⟨q,Finset.mem_filter.mpr ⟨h _ e y,e⟩⟩,Finset.mem_attach _ _,rfl⟩

end Batch
end HaefligerThurston.Paths
