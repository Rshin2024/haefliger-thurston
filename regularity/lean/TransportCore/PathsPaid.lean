import TransportCore.PathsCubeHeight

/-!
# Simultaneous signed occurrence bounds

A single derivation controls every probe at once. This distinction
matters for incidence, since an independent expression at each
vertex would not itself be a simultaneous list of occurrences.
-/

noncomputable section
namespace FiniteOrderTools.Paths
open Refinement Finsupp
open scoped Classical

variable {A B T U I J : Type} [AddCommGroup A] [AddCommGroup B]

inductive Paid (gen : T → A) (ok : T → Prop) (bill : T → I → ℕ) : (I → ℕ) → A → Prop
  | zero : Paid gen ok bill 0 0
  | one {t} : ok t → Paid gen ok bill (bill t) (gen t)
  | neg {r a} : Paid gen ok bill r a → Paid gen ok bill r (-a)
  | add {r s a b} : Paid gen ok bill r a → Paid gen ok bill s b → Paid gen ok bill (r+s) (a+b)
  | raise {r s a} : Paid gen ok bill r a → r ≤ s → Paid gen ok bill s a

lemma charge_mono (f : (I → ℕ) →+ (J → ℕ)) : Monotone f := by
  intro p q e
  have g : q = p+(q-p) := by
    ext i;exact (Nat.add_sub_of_le (e i)).symm
  rw [g,map_add]
  exact fun i => Nat.le_add_right _ _

namespace Paid
variable {gen : T → A} {gen' : U → B} {ok : T → Prop} {ok' : U → Prop}
  {bill : T → I → ℕ} {bill' : U → J → ℕ} {r s : I → ℕ} {a b : A}

lemma empty : Paid gen ok bill r 0 := zero.raise fun _ => Nat.zero_le _

lemma single {t : T} (h : ok t) (e : bill t ≤ r) : Paid gen ok bill r (gen t) :=
  (one h).raise e

lemma sub (ea : Paid gen ok bill r a) (eb : Paid gen ok bill s b) :
    Paid gen ok bill (r+s) (a-b) := by
  rw [sub_eq_add_neg];exact ea.add eb.neg

lemma signed (e : Paid gen ok bill r a) (i : ℕ) :
    Paid gen ok bill r (sign A i a) := by
  induction i with
  | zero => exact e
  | succ i ih => rw [sign_succ];exact ih.neg

lemma natural (e : Paid gen ok bill r a) (k : ℕ) : Paid gen ok bill (k • r) (k • a) := by
  induction k with
  | zero => rw [zero_smul,zero_smul];exact zero
  | succ i ih => rw [succ_nsmul,succ_nsmul];exact ih.add e

lemma integer (e : Paid gen ok bill r a) (k : ℤ) :
    Paid gen ok bill (k.natAbs • r) (k • a) := by
  cases k with
  | ofNat n => simpa using e.natural n
  | negSucc n => simpa using (e.natural (n+1)).neg

lemma sum {α : Type} (S : Finset α) {z : α → A} {c : α → I → ℕ}
    (e : ∀ i ∈ S, Paid gen ok bill (c i) (z i)) :
    Paid gen ok bill (∑ i ∈ S, c i) (∑ i ∈ S, z i) := by
  induction S using Finset.induction_on with
  | empty => simp;exact zero
  | insert i S hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (e i (Finset.mem_insert_self ..)).add (ih fun j hj => e _ (Finset.mem_insert_of_mem hj))

lemma map (e : Paid gen ok bill r a) (f : A →+ B) (cost : (I → ℕ) →+ (J → ℕ))
    (h : ∀ t, ok t → Paid gen' ok' bill' (cost (bill t)) (f (gen t))) :
    Paid gen' ok' bill' (cost r) (f a) := by
  induction e with
  | zero => rw [map_zero,map_zero];exact zero
  | one u => exact h _ u
  | neg _ ih => rw [map_neg];exact ih.neg
  | add _ _ ih ik => rw [map_add,map_add];exact ih.add ik
  | raise _ a ih => exact ih.raise (charge_mono cost a)

lemma change (e : Paid gen ok bill r a) (f : A →+ B)
    {fee : U → I → ℕ} (h : ∀ t, ok t → Paid gen' ok' fee (bill t) (f (gen t))) :
    Paid gen' ok' fee r (f a) := e.map f (AddMonoidHom.id _) h

lemma relax (e : Paid gen ok bill r a) {P : T → Prop} (h : ∀ t, ok t → P t) :
    Paid gen P bill r a := e.change (AddMonoidHom.id _) fun t ht => one (h t ht)

lemma mem (e : Paid gen ok bill r a) (S : AddSubgroup A) (h : ∀ t, ok t → gen t ∈ S) :
    a ∈ S := by
  induction e with
  | zero => exact S.zero_mem
  | one u => exact h _ u
  | neg _ ih => exact S.neg_mem ih
  | add _ _ ih ik => exact S.add_mem ih ik
  | raise _ _ ih => exact ih

lemma estimate (e : Paid gen ok bill r a) (φ : A →+ ℤ) (i : I)
    (h : ∀ t, ok t → (φ (gen t)).natAbs ≤ bill t i) : (φ a).natAbs ≤ r i := by
  induction e with
  | zero => simp
  | one v => exact h _ v
  | neg _ ih => rwa [map_neg,Int.natAbs_neg]
  | add _ _ ih ik => rw [map_add];exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add ih ik)
  | raise _ le ih => exact ih.trans (le i)

end Paid
end FiniteOrderTools.Paths
