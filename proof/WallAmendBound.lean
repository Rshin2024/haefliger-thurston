import WallCorrectBound

/-! Bounds at the successive stages of constructing the new rows. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples
open Finsupp HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples Tensor
variable {G B I J : Type} [Monoid G] [Monoid B]
    {h : I → ℕ} {l : J → ℕ} {n m r k q p : ℕ}
    {X : Matrix (shape G) l} {Y : Matrix (shape B) h}
    {φ : Map (shape G) (shape B)}

variable {M t w v a d : ℕ} {S : Test I B} {T : Test J G}

namespace Relative
open Test
variable {b : Relative φ X} {g : I × J → Col (I × J) G}
    {x : Col (I × J) G} {y : Col I B} {z : Col J G}
    {i : I} {j : J}

namespace Efficient
variable (e : b.Efficient S T M p d)


def trialCost (p v d : ℕ) := d+(1+derive (p+1) v+1)+1

def amendCost (p v d t : ℕ) :=
  let j := trialCost p v d
  j+(j+derive (p+1) t+repairCost p t d (p+1))+1

include e

lemma initial (h : I → ℕ) :
    (joint S T).limited (ht h l) (front h X) M (p+1) d := by
  rintro k ⟨i,j⟩ le ⟨a,c⟩
  dsimp only [ht] at le
  dsimp only [front,ht]
  by_cases t : l j = 0
  · rw [zero_row X t,map_zero,map_zero]
    exact batch_zero ..
  rw [show h i+l j-1=h i+(l j-1) by omega]
  exact Terms.signed (insert h a (e.limited k j (by omega) c)) _

lemma trial_rows (a : S.limited h Y.row M (p+1) v) :
    (joint S T).limited (ht h l) (b.trial Y) M (p+1) (trialCost p v d) := by
  intro k i l' m
  have u := e.drop_one (node_item (ht h l) m)
  have y := Test.differential Y.small a l' u
  exact Test.sum (e.initial h _ _ l' m) (e.place_many y)

lemma amended (a : S.limited h Y.row M (p+1) v)
    (z : Decreases (ht h l) g)
    (c : (joint S T).limited (ht h l) g M (p+1) t) :
    (joint S T).limited (ht h l) (b.amend Y g) M (p+1) (amendCost p v d t) := by
  intro k i l' m
  have u := e.trial_rows a k i l' m
  rw [amend]
  by_cases f : ht h l i-1 = 0
  · have w : run h l g (b.trial Y i) = 0 := by
      have h' := b.trial_weight Y i
      rw [f] at h'
      exact total_bottom z h'
    rw [w,map_zero,sub_zero]
    exact promoted (by dsimp only [amendCost];omega) u
  · have v' := Test.differential z c (by omega) u
    have q : old h i ≤ p+1 :=
      (Nat.le_add_right _ _).trans l'
    have b' := e.correct_bound z c (by omega) v' q
    rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr f)] at b'
    exact Test.sub u b'

end Efficient
end Relative
end HaefligerThurston.Wall.Tuples
