import TransportCore.WallEZ
import Mathlib.Data.Nat.Choose.Basic

/-! Signed occurrence counts. The label test can include arbitrary
support and size conditions. No cancellation is needed for these bounds. -/
noncomputable section
namespace FiniteOrderTools.Refinement.Tuples
variable {X Y Z W : Type} {n m k : ℕ}


inductive Terms {A : Type} [AddCommGroup A] (P : A → Prop) : ℕ → A → Prop
  | zero : Terms P 0 0
  | single {a : A} : P a → Terms P 1 a
  | neg {n a} : Terms P n a → Terms P n (-a)
  | add {n m a b} : Terms P n a → Terms P m b → Terms P (n+m) (a+b)
  | enlarge {n m a} : Terms P n a → n ≤ m → Terms P m a

namespace Terms
variable {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    {P : A → Prop} {Q : B → Prop} {R : C → Prop} {a a' : A} {b : B}

lemma empty : Terms P n 0 := zero.enlarge (Nat.zero_le _)
lemma sub (h : Terms P n a) (j : Terms P m a') : Terms P (n+m) (a-a') := by
  rw [sub_eq_add_neg];exact h.add j.neg

lemma signed (h : Terms P n a) (k : ℕ) : Terms P n (sign A k a) := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih.neg

lemma map (h : Terms P n a) (f : A →+ B)
    (e : ∀ x, P x → Terms Q m (f x)) : Terms Q (n*m) (f a) := by
  induction h with
  | zero => rw [map_zero];exact empty
  | single p => rw [one_mul];exact e _ p
  | neg _ ih => rw [map_neg];exact ih.neg
  | add _ _ ih ik => rw [map_add,add_mul];exact ih.add ik
  | enlarge _ l ih => exact ih.enlarge (Nat.mul_le_mul_right _ l)

lemma change (h : Terms P n a) (f : A →+ B) (e : ∀ x, P x → Q (f x)) :
    Terms Q n (f a) := by
  simpa only [mul_one] using h.map f (fun x p => single (e x p))

lemma relax (h : Terms P n a) {S : A → Prop} (e : ∀ x, P x → S x) : Terms S n a :=
  h.change (AddMonoidHom.id _) e

lemma binary (h : Terms P n a) (p : Terms Q m b) (f : A →+ B →+ C)
    (e : ∀ x, P x → ∀ y, Q y → Terms R k (f x y)) :
    Terms R (n*(m*k)) (f a b) := by
  let fn : A →+ C := {
    toFun x := f x b
    map_zero' := by simp
    map_add' x y := by simp }
  exact h.map fn (fun x hx => p.map (f x) (e x hx))

lemma mem (h : Terms P n a) (L : AddSubgroup A) (e : ∀ z, P z → z ∈ L) : a ∈ L := by
  induction h with
  | zero => exact L.zero_mem
  | single p => exact e _ p
  | neg _ ih => exact L.neg_mem ih
  | add _ _ ih ik => exact L.add_mem ih ik
  | enlarge _ _ ih => exact ih

end Terms

def atom (S : Set X) (n : ℕ) (z : Normal X) :=
  ∃ l : List X, l.length = n+1 ∧ (∀ x ∈ l, x ∈ S) ∧ z = simplex l

abbrev Limited (S : Set X) (n k : ℕ) := Terms (atom S n) k

end FiniteOrderTools.Refinement.Tuples
