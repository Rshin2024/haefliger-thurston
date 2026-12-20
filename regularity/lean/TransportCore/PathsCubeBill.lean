import TransportCore.PathsCubePrice

/-!
# The static-coordinate estimate

Every surviving projected cell in codimension one carries a static
coordinate of an original vertex. This transfers the old incidence
bound to the whole projected cycle, uniformly in the side length.
-/

noncomputable section
namespace FiniteOrderTools.Paths
open Refinement Refinement.Tuples
open Finsupp (single)
open scoped Classical

variable {T A I : Type} [AddCommGroup A]

def restrictCost (P : I → Prop) : (I → ℕ) →+ (I → ℕ) where
  toFun f := fun i => if P i then f i else 0
  map_zero' := by funext i;simp
  map_add' := by intros;funext i;by_cases h : P i <;> simp [h]

lemma restrictCost_val (P : I → Prop) (c : I → ℕ) (i : I) :
    restrictCost P c i = if P i then c i else 0 := rfl

lemma Paid.constrain {gen : T → A} {P : T → Prop} {bill : T → I → ℕ} {r r' : I → ℕ} {a : A}
    (e : Paid gen P bill r a)
    (h : ∀ i, r i ≤ r' i ∨ ∀ t, P t → bill t i = 0) : Paid gen P bill r' a := by
  let W := fun i => r i ≤ r' i
  refine (e.map (AddMonoidHom.id _) (restrictCost W) (gen':=gen) (ok':=P) (bill':=bill) ?_).raise ?_
  · intro t ht
    refine Paid.single ht ?_
    intro i
    rw [restrictCost_val]
    split
    · exact le_rfl
    · rename_i b;exact ((h i).resolve_left b _ ht).le
  intro i
  rw [restrictCost_val]
  split
  · exact ‹W i›
  · exact Nat.zero_le _

namespace Cube
variable {n w D M : ℕ} {z : Raw ℕ}

def Source (n M : ℕ) (l : List ℕ) := l.length=n+1 ∧ ∀ i ∈ l, i ≤ M
def Basic (d M : ℕ) (c : Cell n) := c.dim=d ∧ c.fits M

def scan (d : ℕ) (g : List ℕ) := (g.take d).toFinset

lemma scan_size (d : ℕ) (g : List ℕ) : (scan d g).card ≤ d :=
  (List.toFinset_card_le _).trans (by simp)

lemma scan_hit {g : List ℕ} (a : g.length=n) {x : ℕ} (h : x ∈ g) : x ∈ scan n g := by
  rw [scan,List.mem_toFinset,List.take_of_length_le a.le]
  exact h

lemma static_bill {l : List ℕ} (e : Source n M l) :
    Paid baseCell (Basic n M) chargeCell
      (rate ((growth M)^(n+1)) (5^(n+1)) (scan (n+1)) (charge l))
      (collapse id (n+1) (word l)) := by
  have h : l ≠ [] := by intro b;have s := e.1;rw [b] at s;simp at s
  have b := collapse_price (p:=id) e.2 h (n+1)
  refine (b.constrain ?_).relax ?_
  · intro i
    cases i with
    | none => exact .inl (by simp [charge,price])
    | some g =>
      by_cases a : ∃ x ∈ scan (n+1) g, x ∈ l
      · exact .inl (rate_point a)
      right
      intro c hc
      rw [chargeCell,ticket_fee]
      apply ite_eq_right
      intro s
      have q : c.dim=n := Nat.succ.inj (hc.size.trans e.1)
      obtain ⟨x,hx,t⟩ := hc.retained (by omega) g s
      exact a ⟨x,scan_hit s.length t,hx⟩
  intro c a
  exact ⟨Nat.succ.inj (a.size.trans e.1),a.bound⟩

def bulk (n M w : ℕ) := (growth M)^(n+1)*w
def localCost (n D : ℕ) := 5^(n+1)*((n+1)*D)

lemma static_all (e : ListCost (Source n M) (allot w D) z) :
    Paid baseCell (Basic n M) chargeCell (allot (bulk n M w) (localCost n D))
      (collapse id (n+1) z) :=
  e.transfer _ _ _ _ (scan _) (scan_size _) (fun _ a => static_bill a)

lemma projection_box (e : ListCost (Source n M) (allot w D) z) :
    collapse id (n+1) z ∈ Box (n+1) n M ℤ :=
  (static_all e).mem _ fun _ b => box_single _ b.1 b.2 _

lemma base_estimate (c k : Cell n) :
    ((baseCell k) c).natAbs ≤ chargeCell k (some c.anchor) := by
  by_cases e : c = k
  · subst k
    rw [baseCell,Finsupp.single_eq_same,chargeCell,ticket_fee,ite_eq_left c.at_anchor]
    exact le_rfl
  rw [baseCell,Finsupp.single_eq_of_ne e]; exact Nat.zero_le _

lemma projection_local (e : ListCost (Source n M) (allot w D) z) (c : Cell (n+1)) :
    ((collapse id (n+1) z) c).natAbs ≤ localCost n D :=
  (static_all e).estimate (Finsupp.applyAddHom c) (some c.anchor) (fun _ _ => base_estimate _ _)

lemma drag_estimate (c k : Cell (n+1)) : (drag (baseCell k) c).natAbs ≤ 1 := by
  cases k with
  | edge i k => rw [baseCell,← V_one,drag_V,Finsupp.zero_apply];exact Nat.zero_le _
  | point i k =>
    rw [baseCell,← H_one,drag_H,strip_sum,Finsupp.finsetSum_apply]
    cases c with
    | point j c =>
      rw [Finset.sum_eq_zero (fun _ _ => V_point _ _ _ _)]
      exact Nat.zero_le _
    | edge j c =>
      simp only [V_edge,Finset.sum_ite_eq',Finset.mem_range]
      by_cases e : c = k
      · subst k;rw [Finsupp.single_eq_same];split <;> decide
      rw [Finsupp.single_eq_of_ne e,ite_self];exact Nat.zero_le _

lemma projection_bulk (e : ListCost (Source n M) (allot w D) z) (c : Cell (n+1)) :
    (drag (collapse id (n+1) z) c).natAbs ≤ bulk n M w :=
  (static_all e).estimate ((Finsupp.applyAddHom c).comp drag) none (fun _ _ => drag_estimate _ _)

lemma no_empty (e : ListCost (Source n M) (allot w D) z) : emptyWeight ℕ z = 0 := by
  apply AddMonoidHom.mem_ker.mp
  apply e.mem
  rintro (_|⟨x,xs⟩) a
  · have := a.1;simp at this
  exact AddMonoidHom.mem_ker.mpr (empty_cons _ _)

end Cube
end FiniteOrderTools.Paths
