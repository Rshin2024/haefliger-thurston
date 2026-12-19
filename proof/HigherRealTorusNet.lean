import HigherRealTorusFaces
import PairedCycle

/-! The finite input graph of the paired lift is obtained directly
from the paired terms. The number of vertices is at most one plus
twice the number of pairs of tuple entries. -/

noncomputable section
namespace HaefligerThurston.Prelim
open Finsupp Refinement Refinement.Tuples Wall Wall.Tuples Wall.Tuples.Tensor
open Wall.Tuples.Paired
open scoped Classical

variable {G I : Type} [Group G] {h : I → ℕ} {p s n k M l : ℕ}
    {U : ℕ → Set G} {V : Set G} {R : ℕ → Set (G × G)} {T : Set (G × G)} {S : Set I}
    {X : Matrix (shape G) h} {i : I} {x y : Col I G}

lemma MatchedPair.weaken {T' : Set (G × G)} (u : MatchedPair h S p T x) (e : T ⊆ T') :
    MatchedPair h S p T' x := by
  obtain ⟨i,hi,hp,v,hv,h₁,h₂,ha,hx⟩ := u
  exact ⟨i,hi,hp,v,hv,h₁,h₂,fun _ q => e (ha _ q),hx⟩

lemma finite_matches (a : Terms (MatchedPair h S p T) l x) :
    ∃ A : Finset (G × G), A.card ≤ (p+1)*l ∧ (A:Set (G×G)) ⊆ T ∧
      Terms (MatchedPair h S p (A:Set (G×G))) l x := by
  induction a with
  | zero => exact ⟨∅,by simp,by simp,.empty⟩
  | single z =>
    obtain ⟨i,hi,hp,v,hv,h₁,h₂,ha,hx⟩ := z
    exact ⟨v.toFinset,v.toFinset_card_le.trans (by omega),
      fun _ e => ha _ (List.mem_toFinset.mp e),
      .single ⟨i,hi,hp,v,hv,h₁,h₂,fun _ e => List.mem_toFinset.mpr e,hx⟩⟩
  | neg _ ih =>
    obtain ⟨A,la,e,u⟩ := ih
    exact ⟨A,la,e,u.neg⟩
  | add _ _ j t =>
    obtain ⟨A,la,e,u⟩ := j
    obtain ⟨B,lb,f,w⟩ := t
    refine ⟨A ∪ B,(Finset.card_union_le _ _).trans ?_,?_,?_⟩
    · rw [mul_add]; exact Nat.add_le_add la lb
    · rw [Finset.coe_union];exact Set.union_subset e f
    · rw [Finset.coe_union]
      exact (u.relax fun _ h => h.weaken Set.subset_union_left).add
        (w.relax fun _ h => h.weaken Set.subset_union_right)
  | enlarge _ b ih =>
    obtain ⟨A,la,e,u⟩ := ih
    exact ⟨A,la.trans (Nat.mul_le_mul_left _ b),e,u.enlarge b⟩

def graph (A : Finset (G × G)) : Net G where
  points := insert 1 (A.image Prod.fst ∪ A.image Prod.snd)
  unit := Finset.mem_insert_self ..
  pairs a b := (a,b) ∈ A
  ends := by
    intro a b h
    exact ⟨Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ h)),
      Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ h))⟩

lemma graph_count (A : Finset (G × G)) : (graph A).points.card ≤ 2*A.card+1 := by
  apply (Finset.card_insert_le _ _).trans
  rw [two_mul]
  exact Nat.add_le_add_right ((Finset.card_union_le _ _).trans
    (Nat.add_le_add Finset.card_image_le Finset.card_image_le)) _

lemma graph_couple {A : Finset (G × G)} (e : MatchedPair h S p (A:Set (G×G)) x) :
    (graph A).couple S h p x := by
  obtain ⟨i,hi,hp,v,hv,h₁,h₂,ha,hx⟩ := e
  refine ⟨i,hi,_,_,?_,?_,h₁,h₂,?_,hx⟩
  · rw [← List.length_pos_iff,List.length_map];omega
  · rwa [List.length_map]
  · exact ((graph A).paint S).indexed v _ _ fun t ht => (graph A).belongs S (ha t ht)

theorem Process.for_paired (P : Process X S p M k U R V)
    (a : Terms (Lower h S p p (U p)) l x) (e : classes (X.d x) = 0) :
    ∃ (w z : Col I G) (A : Finset (G × G)),
      Terms (Centered h S (p+1) p V) (bill p M k l p) w ∧
      Terms ((graph A).couple S h p) (bill p M k l p) z ∧
      classes (x - X.d w) = classes z ∧ classes (X.d z) = 0 ∧
      A.card ≤ (p+1)*bill p M k l p ∧ (A : Set (G × G)) ⊆ R 0 := by
  obtain ⟨w,z,hw,hz,eq,cy⟩ := P.normalized a e
  obtain ⟨A,ha,he,h⟩ := finite_matches hz
  exact ⟨w,z,A,hw,h.relax (fun _ => graph_couple),eq,cy,ha,he⟩

end HaefligerThurston.Prelim
