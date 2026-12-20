import WallAmend

/-! Construct rows by total height. A row whose height is not yet
reached retains only its prescribed vertical leading differential. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples
open Finsupp HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples Tensor
variable {G B I J : Type} [Monoid G] [Monoid B]
    {h : I → ℕ} {l : J → ℕ} {n m r k q p : ℕ}
    {X : Matrix (shape G) l} {Y : Matrix (shape B) h}
    {φ : Map (shape G) (shape B)}

namespace Relative
variable {U V : Type} [AddCommGroup U] [AddCommGroup V]
    {x : Col (I × J) G} {z : Col J G} {y : Col I B} {i : I} {j : J}
    (b : Relative φ X)

variable {g : I × J → Col (I × J) G}


variable (Y : Matrix (shape B) h)

def stepRows : ℕ → I × J → Col (I × J) G
  | 0 => front h X
  | n+1 => fun a =>
      if ht h l a = n then b.amend Y (stepRows n) a else stepRows n a

lemma next (n : ℕ) (a : I × J) : b.stepRows Y (n+1) a =
    if ht h l a = n then b.amend Y (b.stepRows Y n) a else b.stepRows Y n a := rfl

lemma next_old {a : I × J} (e : ht h l a < n) :
    b.stepRows Y (n+1) a = b.stepRows Y n a := by rw [next,ite_eq_right e.ne]

lemma next_fresh {a : I × J} (e : ht h l a = n) :
    b.stepRows Y (n+1) a = b.amend Y (b.stepRows Y n) a := by rw [next,ite_eq_left e]

lemma step_fixed {a : I × J} (e : ht h l a < n) (w : n ≤ m) :
    b.stepRows Y m a = b.stepRows Y n a := by
  induction m,w using Nat.le_induction with
  | base => rfl
  | succ i t ih => rw [b.next_old Y (e.trans_le t),ih]

theorem admissible (n : ℕ) : b.Admissible Y (b.stepRows Y n) n := by
  induction n with
  | zero =>
    rw [stepRows]
    refine ⟨front_decrease h X,front_weight h X,?_,fun _ u => (Nat.not_lt_zero _ u).elim,
      fun _ u => (Nat.not_lt_zero _ u).elim⟩
    intro a
    rw [sub_self];exact AddSubgroup.zero_mem _
  | succ n ih =>
    have u : Decreases (ht h l) (b.stepRows Y (n+1)) := by
      intro a
      rw [next]
      split
      · exact ih.amend_small a
      · exact ih.dec a
    refine ⟨u,?_,?_,?_,?_⟩
    · intro a
      rw [next]
      split
      · exact ih.amend_weight a
      · exact ih.wt a
    · intro a
      rw [next]
      split
      · exact ih.amend_prior a
      · exact ih.prior a
    · intro a w
      rw [total_same _ (g':=b.stepRows Y n) (h:=ht h l)
        (fun _ d => b.next_old Y d) (low_mono (Nat.le_of_lt_succ w) (u a))]
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ w) with t|t
      · rw [b.next_old Y t]; exact ih.flat a t
      · rw [b.next_fresh Y t];exact ih.amend_cycle t.le
    · intro a w
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ w) with t|t
      · rw [b.next_old Y t];exact ih.projects a t
      · rw [b.next_fresh Y t,b.amend_drop];rfl

end Relative
end HaefligerThurston.Wall.Tuples
