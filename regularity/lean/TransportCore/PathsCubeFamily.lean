import TransportCore.PathsCubeJoint

/-! The joint estimate on a finitely supported family of cycles. -/

noncomputable section
namespace FiniteOrderTools.Paths
open Refinement Refinement.Tuples
open Finsupp (single)
open scoped Classical

variable {I X : Type} {P : List X → Prop} {n M w D : ℕ}

def packWord (q : I × List X) : I →₀ Raw X := single q.1 (word q.2)

abbrev Pack (I : Type) (P : List X → Prop) :=
  Paid (@packWord I X) (fun q => P q.2) (fun q => charge q.2)

namespace Pack
variable {z : I →₀ Raw X} {b : Budget X}

lemma separate (e : Pack I P b z) (S : Finset I) :
    ∃ r : I → Budget X, (∀ i, ListCost P (r i) (z i)) ∧ (∑ i ∈ S, r i) ≤ b := by
  induction e with
  | zero => exact ⟨0,fun i => by rw [Finsupp.zero_apply];exact Paid.empty,by simp⟩
  | @one q h =>
    obtain ⟨j,l⟩ := q
    refine ⟨fun i => if i=j then charge l else 0,?_,?_⟩
    · intro i
      change ListCost _ _ (single j (word l) i)
      by_cases a : i=j
      · subst j;simp only [Finsupp.single_eq_same,ite_true];exact Paid.one h
      rw [Finsupp.single_eq_of_ne a];exact Paid.empty
    rw [Finset.sum_ite_eq']
    split
    · exact le_rfl
    · exact fun _ => Nat.zero_le _
  | neg _ ih =>
    obtain ⟨r,p,t⟩ := ih
    exact ⟨r,fun i => by rw [Finsupp.neg_apply];exact (p i).neg,t⟩
  | add _ _ ih ik =>
    obtain ⟨r,p,t⟩ := ih
    obtain ⟨s,q,u⟩ := ik
    exact ⟨fun i => r i+s i,fun i => by rw [Finsupp.add_apply];exact (p i).add (q i),
      by rw [Finset.sum_add_distrib];exact fun i => Nat.add_le_add (t i) (u i)⟩
  | raise _ le ih =>
    obtain ⟨r,p,t⟩ := ih
    exact ⟨r,p,t.trans le⟩

lemma combine (S : Finset I) (u : I → Raw X) (r : I → Budget X) (e : ∀ i ∈ S, ListCost P (r i) (u i))
    (a : (∑ i ∈ S, r i) ≤ b) : Pack I P b (∑ i ∈ S, single i (u i)) := by
  refine (Paid.sum S (c:=r) ?_).raise a
  intro i hi
  exact (e i hi).change (Finsupp.singleAddHom i)
    (fun l h => Paid.one (t:=(i,l)) h)

end Pack

namespace Cube
variable {u : I →₀ Raw ℕ}

theorem family (e : Pack I (Source n M) (allot w D) u)
    (a : ∀ i, boundary ℕ (u i)=0) :
    ∃ v : I →₀ Raw ℕ, (∀ i, boundary ℕ (v i)=u i) ∧ v.support ⊆ u.support ∧
      Pack I (Source (n+1) (jointRange n M w D))
        (allot (jointWidth n M w D) (incidence n D)) v := by
  obtain ⟨r,p,t⟩ := e.separate u.support
  obtain ⟨y,b,q,h⟩ := joint t (fun i _ => p i)
    (fun i hi => Finsupp.mem_support_iff.mp hi) (fun i _ => a i)
  refine ⟨_,?_,?_,Pack.combine u.support y b (fun i hi => (q i hi).2) h⟩
  · intro i
    rw [Finsupp.finsetSum_apply]
    by_cases hs : i ∈ u.support
    · rw [Finset.sum_eq_single_of_mem i hs]
      · rw [Finsupp.single_eq_same]
        exact (q i hs).1
      · intro j _ ne;exact Finsupp.single_eq_of_ne ne.symm
    rw [Finset.sum_eq_zero (f:=fun j => single j (y j) i) (fun j hj => Finsupp.single_eq_of_ne
      (fun eq => hs (eq.symm ▸ hj))),map_zero,Finsupp.notMem_support_iff.mp hs]
  · intro i hi
    by_contra k
    apply Finsupp.mem_support_iff.mp hi
    rw [Finsupp.finsetSum_apply]
    exact Finset.sum_eq_zero fun j hj => Finsupp.single_eq_of_ne (fun b => k (b.symm ▸ hj))

end Cube
end FiniteOrderTools.Paths
