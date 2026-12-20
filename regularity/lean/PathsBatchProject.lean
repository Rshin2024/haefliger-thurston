import PathsBatchBoundary

/-!
# Restriction to a single tower

The coefficient differential on infinite arrays agrees locally with
the finite-support Wall differential whenever the coefficients agree
at the station and at every immediate predecessor.
-/

noncomputable section
namespace HaefligerThurston.Paths
open Fourier Fourier.Tower Smooth Sheets Filter Assembly Wall
open Refinement Refinement.Tuples
open Finsupp (single singleAddHom)
open scoped Classical Diagram

lemma Closed.support {I A M : Type} [Ring A] [AddCommGroup M]
    {D : DGA A} {L : Shape D} {h : I → ℕ} {X : Matrix L h} {live : I → Prop}
    (a : Closed X live) (W : Left L M)
    {u : I →₀ M} (e : u ∈ held M live) :
    W.run X u ∈ held M live := by
  apply each_mem
  intro i hi
  rw [W.run_single]
  apply AddSubgroup.add_mem _ (held_single (e i hi) _)
  intro j hj
  apply a i (e i hi)
  apply Finsupp.mem_support_iff.mpr
  intro g
  apply Finsupp.mem_support_iff.mp hj
  rw [W.attach_apply,g,map_zero,AddMonoidHom.zero_apply]

namespace Batch

variable {ι J I U : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {b : Bootstrap.Parameters} {Q : Round.Plan ι b} {τ : Trace Q J}
  {L : Tower.Levels τ.family} {t m a r n : ℕ} {R : Gauge.Rates}
  (B : Batch τ L t R m a I) (i : I)

def project : ((B.run i).Key →₀ Bundle ι) →+ (B.Station → Bundle ι) :=
  Finsupp.liftAddHom fun q =>
  { toFun := fun z s => if B.name s=⟨i,q⟩ then z else 0
    map_zero' := by funext s;simp
    map_add' := by intro x y;funext s;simp;split <;> simp }

lemma project_single (q : (B.run i).Key) (z : Bundle ι) (s : B.Station) :
    B.project i (single q z) s = if B.name s=⟨i,q⟩ then z else 0 := by
  rw [project,Finsupp.liftAddHom_apply_single];rfl

lemma project_at (x : (B.run i).Key →₀ Bundle ι) (u : ↥(B.run i).carrier) :
    B.project i x ⟨i,u⟩ = x u.val := by
  induction x using Finsupp.induction with
  | zero => rw [map_zero];rfl
  | single_add q z x _ _ ih =>
    rw [map_add,Pi.add_apply,ih,Finsupp.add_apply,B.project_single,Finsupp.single_apply]
    have h : B.name ⟨i,u⟩=⟨i,q⟩ ↔ q=u.val :=
      ⟨fun e => (eq_of_heq (Sigma.mk.inj e).2).symm,fun e => by rw [e];rfl⟩
    rw [if_congr h rfl rfl]

lemma step_apply (x : B.Station → Bundle ι) (d : B.Station) :
    B.step x d = sign _ (B.height d) ((W ι).d (x d)) +
      ∑ e ∈ B.incoming d, B.fire e (x (B.src e)) := rfl

lemma project_column (q u : ↥(B.run i).carrier) (z : Bundle ι) :
    B.step (B.project i (single q.val z)) ⟨i,u⟩ =
      (W ι).run (B.run i).matrix (single q.val z) u.val := by
  rw [B.step_apply,B.project_at,(B.run i).action_at]
  congr 1
  · by_cases h : q.val=u.val
    · have v : q=u := Subtype.ext h
      rw [v,Finsupp.single_eq_same,Finsupp.single_eq_same];rfl
    rw [Finsupp.single_eq_of_ne (Ne.symm h),Finsupp.single_eq_of_ne (Ne.symm h),
      map_zero,map_zero]
  refine Eq.trans ?_ (B.from_key i q u (fun _ => z))
  apply Finset.sum_congr rfl
  intro e _
  rw [B.project_single]
  split
  · rfl
  exact map_zero _

lemma project_step (x : (B.run i).Key →₀ Bundle ι)
    (h : x ∈ held (Bundle ι) (· ∈ (B.run i).carrier)) (u : ↥(B.run i).carrier) :
    B.step (B.project i x) ⟨i,u⟩ = (W ι).run (B.run i).matrix x u.val := by
  rw [← Finsupp.sum_single x,Finsupp.sum,map_sum,map_sum,map_sum,
    Finset.sum_apply,Finsupp.finsetSum_apply]
  exact Finset.sum_congr rfl (fun q e => B.project_column i ⟨q,h q e⟩ u _)

end Batch
end HaefligerThurston.Paths
