import PathsRaisedStep

/-! The incoming raised terms with fixed source and target reproduce
the entry of the trimmed and lifted matrix on the original tower. -/

noncomputable section
namespace HaefligerThurston.Paths.Batch
open Fourier Fourier.Tower Smooth Sheets Filter Assembly Wall
open Development (principal)
open Diagram (vertical Orbit)
open Finsupp (single singleAddHom)
open Refinement Refinement.Tuples
open scoped Classical Diagram

variable {ι J I U : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {b : Bootstrap.Parameters} {Q : Round.Plan ι b} {τ : Trace Q J}
  {L : Tower.Levels τ.family} {t m a r n : ℕ} {R : Gauge.Rates}
  (B : Batch τ L t R m a I)

lemma incoming_from {G : Type} [AddCommGroup G] (s d : B.Station) (f : B.Event → G) :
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

variable (i : I) (r : Offer.Ready Q.d t)

abbrev developed (r : Offer.Ready Q.d t) := Development.lifted (B.run i) r

lemma raised_closed (r : Offer.Ready Q.d t) :
    Closed (B.developed i r) (· ∈ (B.run i).carrier) := by
  intro q hq u hu
  apply (B.run i).closes_matrix q hq
  apply Finsupp.mem_support_iff.mpr
  intro e
  apply Finsupp.mem_support_iff.mp hu
  rw [developed,Development.lifted_row _ _ _ _ hq,e,map_zero]

theorem raised_entry (q u : ↥(B.run i).carrier) (z : Raised ι) :
    (∑ e ∈ B.incoming ⟨i,u⟩, if B.name (B.src e)=⟨i,q.val⟩ then B.raisedFire e z else 0) =
      (vertical (principal ι)).act ((B.developed i r).row q.val u.val) z := by
  let s : B.Station := ⟨i,q⟩
  let d : B.Station := ⟨i,u⟩
  change (∑ e ∈ B.incoming d, if B.name (B.src e)=B.name s then B.raisedFire e z else 0) = _
  simp only [B.name_inj.eq_iff]
  rw [B.incoming_from s d (fun e => B.raisedFire e z),developed,
    Development.lifted_row _ _ _ _ q.property,Development.expansion,map_sum,map_sum,
    AddMonoidHom.finsetSum_apply]
  let g (v : (B.run i).Key × Manual.Symbol ι) : Raised ι :=
    (vertical (principal ι)).act (Development.lift ι
      (if v.1=u.val then B.row s v • (Manual.letters ι).atom v.2 else 0)) z
  refine Eq.trans ?_ (Finset.sum_attach (B.row s).support g)
  apply Finset.sum_congr rfl
  intro a _
  have e : B.dst ⟨s,a⟩=d ↔ a.val.1=u.val := by
    rw [← B.name_inj.eq_iff]
    exact ⟨fun w => eq_of_heq (Sigma.mk.inj w).2,fun w => Sigma.ext rfl (heq_of_eq w)⟩
  rw [if_congr e rfl rfl]
  unfold g
  split
  · rw [map_zsmul,map_zsmul];rfl
  rw [map_zero,map_zero,AddMonoidHom.zero_apply]

end HaefligerThurston.Paths.Batch
