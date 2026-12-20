import PathsBatchProject

/-!
# The global locally finite differential squares to zero

The comparison on a double neighborhood uses a single finite input.
No finiteness of the support of the original array is required.
-/

noncomputable section
namespace HaefligerThurston.Paths.Batch
open Fourier Fourier.Tower Smooth Sheets Filter Assembly Wall
open Refinement Refinement.Tuples
open Finsupp (single singleAddHom)
open scoped Classical Diagram

variable {ι J I U : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {b : Bootstrap.Parameters} {Q : Round.Plan ι b} {τ : Trace Q J}
  {L : Tower.Levels τ.family} {t m a r n : ℕ} {R : Gauge.Rates}
  (B : Batch τ L t R m a I) (i : I)

def around (u : ↥(B.run i).carrier) : Finset ↥(B.run i).carrier :=
  insert u (((B.incoming ⟨i,u⟩).image B.src).preimage
    (fun q : ↥(B.run i).carrier => (⟨i,q⟩ : B.Station)) (by intro _ _ _ _ e;exact eq_of_heq (Sigma.mk.inj e).2))

lemma around_self (u : ↥(B.run i).carrier) : u ∈ B.around i u :=
  Finset.mem_insert_self _ _

lemma around_incoming {u : ↥(B.run i).carrier} {e : B.Event}
    (h : e ∈ B.incoming ⟨i,u⟩) :
    ∃ q ∈ B.around i u, B.src e = ⟨i,q⟩ := by
  obtain ⟨⟨j,q⟩,c⟩ := e
  have w : j=i := congrArg Sigma.fst (B.mem_incoming.mp h)
  subst j
  refine ⟨q,?_,rfl⟩
  apply Finset.mem_insert.mpr
  right
  apply Finset.mem_preimage.mpr
  exact Finset.mem_image.mpr ⟨_,h,rfl⟩

theorem local_step (u : ↥(B.run i).carrier) (f : B.Station → Bundle ι)
    (x : (B.run i).Key →₀ Bundle ι)
    (h : x ∈ held (Bundle ι) (· ∈ (B.run i).carrier))
    (a : ∀ q ∈ B.around i u, f ⟨i,q⟩ = x q.val) :
    B.step f ⟨i,u⟩ = (W ι).run (B.run i).matrix x u.val := by
  rw [←B.project_step i x h,B.step_apply,B.step_apply,a u (B.around_self i u),B.project_at]
  congr 1
  apply Finset.sum_congr rfl
  intro e he
  obtain ⟨q,m,p⟩ := B.around_incoming i he
  rw [p,B.project_at,a q m]

def cut (S : Finset ↥(B.run i).carrier) (f : B.Station → Bundle ι) :
    (B.run i).Key →₀ Bundle ι :=
  ∑ q ∈ S, single q.val (f ⟨i,q⟩)

lemma cut_at (S : Finset ↥(B.run i).carrier) (f : B.Station → Bundle ι)
    {q : ↥(B.run i).carrier} (a : q ∈ S) :
    B.cut i S f q.val = f ⟨i,q⟩ := by
  rw [cut,Finsupp.finsetSum_apply,Finset.sum_eq_single_of_mem q a,Finsupp.single_eq_same]
  exact fun _ _ ne => Finsupp.single_eq_of_ne (fun h => ne (Subtype.ext h.symm))

lemma cut_held (S : Finset ↥(B.run i).carrier) (f : B.Station → Bundle ι) :
    B.cut i S f ∈ held (Bundle ι) (· ∈ (B.run i).carrier) :=
  sum_mem (fun q _ => held_single q.property _)

theorem step_square (f : B.Station → Bundle ι) : B.step (B.step f) = 0 := by
  funext d
  obtain ⟨i,u⟩ := d
  let S := (B.around i u).biUnion (B.around i)
  have h := B.cut_held i S f
  refine (B.local_step i u _ _ ((B.run i).closes_matrix.support (W ι) h) ?_).trans ?_
  · intro q hq
    exact B.local_step i q _ _ h (fun v hv =>
      (B.cut_at i S f (Finset.mem_biUnion.mpr ⟨q,hq,hv⟩)).symm)
  rw [Left.run_sq];rfl

end HaefligerThurston.Paths.Batch
