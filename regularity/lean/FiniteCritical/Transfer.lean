import FiniteCritical.CriticalShift
import FiniteCritical.WordBounds

/-! # Column-wise infinite-to-finite reduction

We retain the fixed-width correction words in parallel. Their tails are
obtained from the actual unprocessed maps and the column limits. This
removes any need for a second infinite product.
-/

namespace Critical.Transfer
open Equiv Set Shift Word
open scoped commutatorElement

variable {G ι : Type*} [Group G] (is : List ι) (A : ι → G)
  (b c : ℕ → ι → G) (Y : ℕ → G)

def rest (j : ℕ) : G := (Word.word is A (c j))⁻¹ * Y j

abbrev Width (is : List ι) := Fin (2 * is.length + 1)

def pair (k : Width is) (j : ℕ) : G × G :=
  (Word.errors is A (b j) (c (j+1)))[k.val]'(by rw [Word.errors_length]; exact k.isLt)

theorem pair_mem (k : Width is) (j : ℕ) :
    pair is A b c k j ∈ Word.errors is A (b j) (c (j+1)) :=
  List.getElem_mem _

theorem recover_pairs (j : ℕ) :
    ((List.finRange (2 * is.length + 1)).map fun k => pair is A b c k j) =
      Word.errors is A (b j) (c (j+1)) := by
  apply List.ext_getElem
  · rw [List.length_map,List.length_finRange,Word.errors_length]
  intro i hi hj
  rw [List.getElem_map,List.getElem_finRange]
  rfl

theorem step (col : ∀ j i, c j i = b j i * c (j+1) i)
    (row : ∀ j, Y j = Word.word is A (b j) * Y (j+1)) (j : ℕ) :
    rest is A c Y j =
    Word.word (List.finRange (2 * is.length + 1))
      (fun k => (pair is A b c k j).1) (fun k => (pair is A b c k j).2) *
      rest is A c Y (j+1) := by
  have he : (fun i => b j i * c (j+1) i) = c j := funext (fun i => (col j i).symm)
  rw [← Word.eval_map,recover_pairs,Word.errors_eval,he]
  unfold rest
  rw [row j]
  simp only [mul_assoc,mul_inv_cancel_left]

/-- Every entry of a swap word is controlled by small letters only. -/
lemma pair_bounds (P : G → Prop) (j : ℕ)
    (bounds : ∀ i ∈ is, P (b j i) ∧ P (c (j+1) i) ∧
      P (A i * b j i * (A i)⁻¹) ∧ P (A i * c (j+1) i * (A i)⁻¹))
    (k : Width is) :
    Word.Short P (10 * is.length + 2) (pair is A b c k j).1 ∧
    Word.Short P (10 * is.length + 2) (pair is A b c k j).2 :=
  errors_bound_of is A (b j) (c (j+1)) P bounds _ (pair_mem is A b c k j)

lemma rest_bounds (P : G → Prop) (j : ℕ)
    (y : P (Y j))
    (bounds : ∀ i ∈ is, P (c j i) ∧ P (A i * c j i * (A i)⁻¹)) :
    Word.Short P (2 * is.length + 1) (rest is A c Y j) :=
  (Word.word_short is A (c j) bounds).inv.mul (Short.of y)

variable {X : Type*}

/-- The entire algebraic transfer from row and column relations and
the pointwise specification of the three types of packed maps. -/
theorem exact_word
    (a : ι → Perm X) (u v : ℕ → ι → Perm X) (y : ℕ → Perm X)
    {S : Set X} {F : ℕ → Perm X} {T U : Perm X}
    {L R : Width is → Perm X} (d : Track S F T)
    (col : ∀ j i, v j i = u j i * v (j+1) i)
    (row : ∀ j, y j = Word.word is a (u j) * y (j+1))
    (sr : ∀ j, Supported S (rest is a v y j))
    (sx : ∀ k j, Supported S (pair is a u v k j).1)
    (sy : ∀ k j, Supported S (pair is a u v k j).2)
    (initial : Reads S F (rest is a v y) U)
    (left : ∀ k, Reads S F (Shift.next (fun j => (pair is a u v k j).1)) (L k))
    (right : ∀ k, Reads S F (Shift.next (fun j => (pair is a u v k j).2)) (R k)) :
    y 0 = Word.word is a (v 0) *
       (⁅U,T⁆ * Word.word (List.finRange (2 * is.length + 1)) L R) := by
  have eq := Shift.bounded d (List.finRange (2 * is.length + 1))
    sr sx sy (step is a u v y col row) initial left right
  rw [← eq,rest,mul_inv_cancel_left]

end Critical.Transfer
