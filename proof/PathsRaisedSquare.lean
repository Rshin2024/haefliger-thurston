import PathsRaisedEntry

/-!
# The raised differential squares to zero on all arrays

A comparison at one station is valid for any finitely supported
agreement on the immediate predecessors. A double neighborhood then
suffices to apply the flatness equation.
-/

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
variable (i : I) (r : Offer.Ready Q.d t)

theorem raised_cell (u : ↥(B.run i).carrier) (x : (B.run i).Key →₀ Raised ι)
    (hx : x ∈ held (Raised ι) (· ∈ (B.run i).carrier)) :
    (vertical (principal ι)).run (B.developed i r) x u.val =
      sign _ (B.height ⟨i,u⟩) ((vertical (principal ι)).d (x u.val)) +
        ∑ q ∈ x.support, ∑ e ∈ B.incoming ⟨i,u⟩,
          if B.name (B.src e)=⟨i,q⟩ then B.raisedFire e (x q) else 0 := by
  rw [each_sum,Finsupp.finsetSum_apply]
  simp only [Left.run_single,Finsupp.add_apply,Left.attach_apply,Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_eq_single u.val,Finsupp.single_eq_same]
    · rfl
    · intro q _ ne;exact Finsupp.single_eq_of_ne ne.symm
    intro t
    rw [Finsupp.notMem_support_iff.mp t,map_zero,map_zero,Finsupp.single_zero,Finsupp.zero_apply]
  exact Finset.sum_congr rfl (fun q h => (B.raised_entry i r ⟨q,hx q h⟩ u _).symm)

theorem raised_local_step (u : ↥(B.run i).carrier) (f : B.Station → Raised ι)
    (x : (B.run i).Key →₀ Raised ι)
    (hx : x ∈ held (Raised ι) (· ∈ (B.run i).carrier))
    (a : ∀ q ∈ B.around i u, f ⟨i,q⟩ = x q.val) :
    B.raisedStep f ⟨i,u⟩ = (vertical (principal ι)).run (B.developed i r) x u.val := by
  rw [B.raised_formula,B.raised_cell i r u x hx,a u (B.around_self i u),Finset.sum_comm (s:=x.support)]
  congr 1
  apply Finset.sum_congr rfl
  intro e he
  obtain ⟨q,hq,k⟩ := B.around_incoming i he
  rw [k,a q hq,Finset.sum_eq_single q.val]
  · exact (ite_eq_left rfl).symm
  · intro v _ ne
    exact ite_eq_right (by intro w;exact ne (eq_of_heq (Sigma.mk.inj w).2).symm)
  intro w
  rw [Finsupp.notMem_support_iff.mp w,map_zero,ite_self]

def raisedCut (S : Finset ↥(B.run i).carrier) (f : B.Station → Raised ι) :
    (B.run i).Key →₀ Raised ι :=
  ∑ q ∈ S, single q.val (f ⟨i,q⟩)

lemma raisedCut_at (S : Finset ↥(B.run i).carrier) (f : B.Station → Raised ι)
    {q : ↥(B.run i).carrier} (a : q ∈ S) :
    B.raisedCut i S f q.val = f ⟨i,q⟩ := by
  rw [raisedCut,Finsupp.finsetSum_apply,Finset.sum_eq_single_of_mem q a,Finsupp.single_eq_same]
  exact fun _ _ ne => Finsupp.single_eq_of_ne (fun h => ne (Subtype.ext h.symm))

lemma raisedCut_held (S : Finset ↥(B.run i).carrier) (f : B.Station → Raised ι) :
    B.raisedCut i S f ∈ held (Raised ι) (· ∈ (B.run i).carrier) :=
  sum_mem (fun q _ => held_single q.property _)

theorem raised_square (r : Offer.Ready Q.d t) (f : B.Station → Raised ι) :
    B.raisedStep (B.raisedStep f)=0 := by
  funext d
  obtain ⟨i,u⟩ := d
  let S := (B.around i u).biUnion (B.around i)
  have h := B.raisedCut_held i S f
  refine (B.raised_local_step i r u _ _ ((B.raised_closed i r).support
    (vertical (principal ι)) h) ?_).trans ?_
  · intro q hq
    exact B.raised_local_step i r q _ _ h (fun v hv =>
      (B.raisedCut_at i S f (Finset.mem_biUnion.mpr ⟨q,hq,hv⟩)).symm)
  rw [Left.run_sq];rfl

theorem raised_step_square (h : B.Good n) (f : B.Station → Orbit (principal ι)) :
    B.raisedStep (B.raisedStep f)=0 := B.raised_square h.actors f

end HaefligerThurston.Paths.Batch
