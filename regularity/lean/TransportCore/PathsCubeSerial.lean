import TransportCore.PathsCubeFill

/-!
# Renumbering fresh vertices in one interval

The interval allocated to a label is disjoint from the original
positions. The incoming charge at each original position controls
its own final charge, even if most positions are unused by this cycle.
-/

noncomputable section
namespace FiniteOrderTools.Paths
open Refinement Refinement.Tuples
open scoped Classical

variable {X : Type} {P : List X → Prop} {d n M w D : ℕ} {r : Budget X} {z : Raw X}

lemma vertices_used (e : ListCost P r z) (a : ∀ l, P l → l.length ≤ d) :
    ∃ S : Finset X, S.card ≤ d*r none ∧ (∀ x ∈ S, 0 < r (some x)) ∧
       ListCost (fun l => P l ∧ ∀ x ∈ l, x ∈ S) r z := by
  induction e with
  | zero => exact ⟨∅,by simp,by simp,Paid.zero⟩
  | @one l h =>
    refine ⟨l.toFinset,?_,?_,Paid.one ⟨h,fun _ hx => List.mem_toFinset.mpr hx⟩⟩
    · rw [charge,ticket_width,mul_one];exact (List.toFinset_card_le _).trans (a _ h)
    · intro x hx
      rw [charge,ticket_fee,ite_eq_left (List.mem_toFinset.mp hx)];exact Nat.zero_lt_one
  | neg _ ih =>
    obtain ⟨S,h,k,g⟩ := ih
    exact ⟨S,h,k,g.neg⟩
  | @add b c u v _ _ ih ik =>
    obtain ⟨S,h,k,g⟩ := ih
    obtain ⟨T,j,m,f⟩ := ik
    refine ⟨S ∪ T,?_,?_,?_⟩
    · rw [Pi.add_apply,mul_add]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add h j)
    · intro x hx
      rw [Pi.add_apply]
      rcases Finset.mem_union.mp hx with u|u
      · exact (k _ u).trans_le (Nat.le_add_right _ _)
      exact (m _ u).trans_le (Nat.le_add_left _ _)
    · exact (g.relax fun _ p => ⟨p.1,fun x hx => Finset.mem_union_left _ (p.2 x hx)⟩).add
        (f.relax fun _ p => ⟨p.1,fun x hx => Finset.mem_union_right _ (p.2 x hx)⟩)
  | raise _ h ih =>
    obtain ⟨S,a,b,c⟩ := ih
    exact ⟨S,a.trans (Nat.mul_le_mul_left _ (h none)),fun _ y => (b _ y).trans_le (h _),
      c.raise h⟩

def orderNo (S : Finset X) (x : X) : ℕ :=
  if h : x ∈ S then (S.equivFin ⟨x,h⟩).val else 0

lemma orderNo_lt {S : Finset X} {x : X} (e : x ∈ S) : orderNo S x < S.card := by
  rw [orderNo,dite_eq_left e];exact (S.equivFin ⟨x,e⟩).isLt

lemma orderNo_inj {S : Finset X} {x y : X} (e : x ∈ S) (f : y ∈ S)
    (h : orderNo S x = orderNo S y) : x=y := by
  rw [orderNo,orderNo,dite_eq_left e,dite_eq_left f] at h
  exact congrArg Subtype.val (S.equivFin.injective (Fin.ext h))

namespace Cube
variable {v u : Node Label} {S : Finset (Node Label)} {b : Budget ℕ} {z : Raw ℕ}

def book (n t : ℕ) (S : Finset (Node Label)) (v : Node Label) : ℕ :=
  if v = put n (recover v.2) then recover v.2 else t + orderNo S v

lemma book_old (n t : ℕ) (S : Finset (Node Label)) (i : ℕ) : book n t S (put n i) = i := by
  rw [book,ite_eq_left (by rfl)];rfl

def lookup (n M t : ℕ) (S : Finset (Node Label)) (i : ℕ) : Finset (Node Label) :=
  if i ≤ M then {put n i} else S.filter (fun v => book n t S v = i)

lemma book_live (h : ∀ v ∈ S, v = put n (recover v.2) → recover v.2 ≤ M)
    {t : ℕ} (ht : M < t) (a : v ∈ S) :
    v ∈ lookup n M t S (book n t S v) ∧ book n t S v < t + S.card := by
  by_cases e : v = put n (recover v.2)
  · have k := h _ a e
    rw [lookup,book,ite_eq_left e,ite_eq_left k,Finset.mem_singleton]
    exact ⟨e,by omega⟩
  have k := orderNo_lt a
  rw [book,ite_eq_right e,lookup,ite_eq_right (by omega : ¬t+orderNo S v ≤ M)]
  exact ⟨Finset.mem_filter.mpr ⟨a,by rw [book,ite_eq_right e]⟩,by omega⟩

lemma lookup_live (h : ∀ v ∈ S, v = put n (recover v.2) → recover v.2 ≤ M)
    {t i : ℕ} (hi : M < i) (a : v ∈ lookup n M t S i) :
    v ∈ S ∧ t + orderNo S v = i := by
  rw [lookup,ite_eq_right hi.not_ge,Finset.mem_filter] at a
  obtain ⟨hv,b⟩ := a
  rw [book] at b
  split at b
  · rename_i e
    have y := h _ hv e;omega
  exact ⟨hv,b⟩

lemma lookup_small (h : ∀ v ∈ S, v = put n (recover v.2) → recover v.2 ≤ M)
    (t i : ℕ) : (lookup n M t S i).card ≤ 1 := by
  by_cases e : i ≤ M
  · rw [lookup,ite_eq_left e];simp
  apply Finset.card_le_one.mpr
  intro x hx y hy
  obtain ⟨a,u⟩ := lookup_live h (Nat.lt_of_not_ge e) hx
  obtain ⟨b,v⟩ := lookup_live h (Nat.lt_of_not_ge e) hy
  exact orderNo_inj a b (by omega)

def truncate (M : ℕ) (b : Budget ℕ) : Budget ℕ
  | none => b none
  | some i => if i ≤ M then b (some i) else 0

lemma truncate_le (M : ℕ) (b : Budget ℕ) : truncate M b ≤ b := by
  intro i;cases i with
  | none => exact le_rfl
  | some i =>
    rw [truncate]
    split
    · exact le_rfl
    exact Nat.zero_le _

lemma truncate_cost (e : ListCost (Source n M) b z) :
    ListCost (Source n M) (truncate M b) z := by
  apply e.constrain
  intro i;cases i with
  | none => exact .inl le_rfl
  | some i =>
    by_cases h : i ≤ M
    · left;rw [truncate,ite_eq_left h]
    right
    intro l p
    rw [charge,ticket_fee]
    exact ite_eq_right (fun hi => h (p.2 i hi))

end Cube
end FiniteOrderTools.Paths
