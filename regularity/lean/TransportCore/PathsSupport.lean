import TransportCore.PathsComparison

/-!
# Exactly which paths can occur

A nonzero coefficient in an expanded chain has an actual descending
path of incidences. Arrow labels come from the corresponding matrix
entries, without products or internal faces.
-/

noncomputable section
namespace FiniteOrderTools.Paths
open Wall Refinement Finsupp
open scoped Classical

variable {I K M A : Type} [AddCommGroup M] [Ring A]
  {D : DGA A} {L : Shape D} {h : I → ℕ}

def vertices (p : Key I K) := p.1 :: p.2.map Prod.snd

lemma vertices_step (i : I) (k : K) (p : Key I K) :
    vertices (step i k p) = i::vertices p := rfl

def held (M : Type) [AddCommGroup M] (P : I → Prop) : AddSubgroup (I →₀ M) where
  carrier := {z | ∀ i ∈ z.support, P i}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy i hi
    rcases Finset.mem_union.mp (support_add hi) with h|h
    · exact hx i h
    · exact hy i h
  neg_mem' := by
    intro x hx i hi
    rw [support_neg] at hi
    exact hx i hi

lemma held_single {P : I → Prop} {i : I} (hi : P i) (z : M) :
    single i z ∈ held M P := by
  intro j hj
  rw [Finset.mem_singleton.mp (support_single_subset hj)]
  exact hi

lemma post_held {V : Type} [AddCommGroup V] (f : M →+ V) {P : Key I K → Prop}
    {u : Chain I K M} (h : u ∈ held M P) : post I K f u ∈ held V P := by
  apply each_mem
  intro p hp
  rw [post_single]; exact held_single (h p hp) _

namespace Alphabet
variable (E : Alphabet L K) (X : Matrix L h)

lemma prepend_sum (i : I) (a : A) (v : Chain I K M) :
    E.prepend i a v = ∑ k ∈ (E.coord a).support, (E.coord a k) • head i k v := by
  have he : E.prepend (M:=M) i a =
      ∑ k ∈ (E.coord a).support, (E.coord a k) • head i k :=
    rfl
  rw [he]
  change AddMonoidHom.eval v (∑ k ∈ (E.coord a).support, (E.coord a k) • head i k) = _
  rw [map_sum];exact Finset.sum_congr rfl fun k _ => by rw [map_zsmul];rfl

lemma prepend_mem (i : I) (a : A) (u : Chain I K M) {S : AddSubgroup (Chain I K M)}
    (e : ∀ k ∈ (E.coord a).support, ∀ p ∈ u.support, single (step i k p) (u p) ∈ S) :
    E.prepend i a u ∈ S := by
  rw [E.prepend_sum]
  apply sum_mem
  intro k hk
  apply AddSubgroup.zsmul_mem
  apply each_mem
  intro p hp
  rw [head_single];exact e k hk p hp

inductive Trace (E : Alphabet L K) (X : Matrix L h) : Key I K → Prop
  | start {i : I} : h i = 0 → Trace E X (i,[])
  | next {i : I} {k : K} {p : Key I K} : p.1 ∈ (X.row i).support →
      k ∈ (E.coord (X.row i p.1)).support → Trace E X p → Trace E X (step i k p)

lemma expand_trace (i : I) (z : M) :
    E.expand X i z ∈ held M (fun p => p.1 = i ∧ E.Trace X p) := by
  induction i using descending X with
  | step i ih =>
    by_cases e : h i = 0
    · rw [E.expand_zero X i e]; exact held_single (i:=(i,[])) ⟨rfl,.start e⟩ _
    rw [E.expand_step X i e]
    apply sum_mem
    intro j hj
    apply E.prepend_mem
    intro k hk p hp
    obtain ⟨u,t⟩ := ih j hj p hp
    rw [← u] at hj hk
    exact held_single ⟨rfl,.next hj hk t⟩ _

lemma paths_trace (v : I →₀ M) :
    E.paths X v ∈ held M (fun p => p.1 ∈ v.support ∧ E.Trace X p) := by
  apply each_mem
  intro i hi
  rw [E.paths_single]
  intro p hp
  obtain ⟨u,t⟩ := E.expand_trace X i _ p hp
  exact ⟨u.symm ▸ hi,t⟩

def wt (p : Key I K) := (p.2.map (fun e => E.degree e.1 + 1)).sum

lemma wt_step (i : I) (k : K) (p : Key I K) :
    E.wt (step i k p) = E.degree k+1+E.wt p := rfl

lemma length_le_wt (p : Key I K) : p.2.length ≤ E.wt p := by
  rcases p with ⟨i,l⟩
  induction l generalizing i with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    obtain ⟨k,j⟩ := a
    change l.length+1 ≤ E.wt (step i k (j,l))
    rw [E.wt_step]
    have e : l.length ≤ E.wt (j,l) := ih j
    omega

variable {E X} {p : Key I K}

lemma Trace.wt (t : E.Trace X p) : E.wt p = h p.1 := by
  induction t with
  | start e => exact e.symm
  | @next i k p e g _ ih =>
    obtain ⟨u,v⟩ := degree_entry (X.homogeneous i) p.1 e
    have w := low_iff.mp (X.small i) p.1 e
    rw [E.wt_step,E.graded_index v g,ih]
    change _ = h i
    omega

lemma Trace.along {R : I → I → Prop} (t : E.Trace X p)
    (tr : ∀ {i j k}, R i j → R j k → R i k)
    (edge : ∀ i j, j ∈ (X.row i).support → R i j) :
    (vertices p).Pairwise R := by
  induction t with
  | start _ => simp [vertices]
  | @next i k p e _ _ ih =>
    rw [vertices_step,List.pairwise_cons]
    refine ⟨?_,ih⟩
    intro j hj
    have b := edge i p.1 e
    rcases List.mem_cons.mp hj with rfl|hm
    · exact b
    · exact tr b ((List.pairwise_cons.mp ih).1 j hm)

lemma Trace.strict (t : E.Trace X p) : (vertices p).Pairwise (fun i j => h j < h i) :=
  t.along (fun a b => lt_trans b a) (fun i => low_iff.mp (X.small i))

end Alphabet
end FiniteOrderTools.Paths
