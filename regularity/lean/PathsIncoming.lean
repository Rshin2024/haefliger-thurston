import PathsMatch

/-! An incoming column on the disjoint union of all outer towers.
Its fiber over the two ordered endpoints is precisely the set of
normalized letters retained in the corresponding matrix entry. -/

noncomputable section
namespace HaefligerThurston.Paths.Batch
open Fourier Fourier.Tower Smooth Sheets Filter Assembly Wall
open Refinement Refinement.Tuples
open scoped Classical Diagram

variable {ι J I U : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {b : Bootstrap.Parameters} {Q : Round.Plan ι b} {τ : Trace Q J}
  {L : Tower.Levels τ.family} {t m a r n : ℕ} {R : Gauge.Rates}
  (B : Batch τ L t R m a I)

def fire (e : B.Event) : Bundle ι →+ Bundle ι :=
  B.amount e • (W ι).act ((Manual.letters ι).atom (B.symbol e))

def leg : Leg B.Event B.Station (Bundle ι) (Bundle ι) where
  endpoint := B.dst
  act := B.fire

lemma leg_finite : B.leg.FiniteAt Set.univ :=
  B.target_count.finite_at B.dst B.first (fun _ _ => B.touches_first _)

def incoming (d : B.Station) := B.leg.inputs Set.univ d

lemma mem_incoming {e : B.Event} {d : B.Station} :
    e ∈ B.incoming d ↔ B.dst e=d :=
  (B.leg.mem_inputs B.leg_finite _ _).trans (and_iff_right trivial)

lemma count_incoming (d : B.Station) : (B.incoming d).card ≤ bound ι Q.d m := by
  obtain ⟨s,b,h⟩ := B.target_count (B.first d)
  exact (Finset.card_le_card (show B.incoming d ⊆ s from fun e he =>
    h e trivial (by change B.touches (B.dst e) _;rw [B.mem_incoming.mp he];exact B.touches_first d))).trans b

lemma from_one (s d : B.Station) (f : B.Event → Bundle ι) :
    (∑ e ∈ B.incoming d, if B.src e=s then f e else 0) =
      ∑ a ∈ (B.row s).support.attach,
        if B.dst ⟨s,a⟩=d then f ⟨s,a⟩ else 0 := by
  rw [← Finset.sum_filter,← Finset.sum_filter]
  symm
  apply Finset.sum_bij (fun a _ => (⟨s,a⟩ : B.Event))
  · intro a ha
    exact Finset.mem_filter.mpr ⟨B.mem_incoming.mpr (Finset.mem_filter.mp ha).2,rfl⟩
  · exact fun _ _ _ _ h => eq_of_heq (Sigma.mk.inj h).2
  · rintro ⟨u,z⟩ hz
    obtain ⟨f,e⟩ := Finset.mem_filter.mp hz
    change u=s at e
    subst u
    exact ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,B.mem_incoming.mp f⟩,rfl⟩
  exact fun _ _ => rfl

abbrev Name := Σ i, (B.run i).Key

def name (s : B.Station) : B.Name := ⟨s.1,s.2.val⟩

lemma name_inj : Function.Injective B.name := by
  rintro ⟨i,p,h⟩ ⟨j,q,g⟩ a
  obtain ⟨rfl,e⟩ := Sigma.mk.inj a
  exact Sigma.ext rfl (heq_of_eq (Subtype.ext (eq_of_heq e)))

theorem from_key (i : I) (q u : ↥(B.run i).carrier) (f : B.Station → Bundle ι) :
    (∑ e ∈ B.incoming ⟨i,u⟩, if B.name (B.src e)=⟨i,q.val⟩ then
      B.fire e (f (B.src e)) else 0) =
    (B.run i).transition q.val u.val (f ⟨i,q⟩) := by
  let s : B.Station := ⟨i,q⟩
  let d : B.Station := ⟨i,u⟩
  change (∑ e ∈ B.incoming d, if B.name (B.src e)=B.name s then
    B.fire e (f (B.src e)) else 0) = _
  simp only [B.name_inj.eq_iff]
  rw [B.from_one s d (fun e => B.fire e (f (B.src e))),Run.transition]
  let g (v : (B.run i).Key × Manual.Symbol ι) : Bundle ι :=
    if v.1=u.val then B.row s v • (W ι).act ((Manual.letters ι).atom v.2) (f s) else 0
  refine Eq.trans ?_ (Finset.sum_attach (B.row s).support g)
  apply Finset.sum_congr rfl
  intro a _
  have e : B.dst ⟨s,a⟩=d ↔ a.val.1=u.val := by
    rw [← B.name_inj.eq_iff]
    exact ⟨fun w => eq_of_heq (Sigma.mk.inj w).2,fun w => Sigma.ext rfl (heq_of_eq w)⟩
  rw [if_congr e rfl rfl]
  rfl

end HaefligerThurston.Paths.Batch
