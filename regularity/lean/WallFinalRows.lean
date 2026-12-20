import WallAmendBound

/-! The total row rate is independent of the frequency cutoff. -/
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


def stageCost (p v d : ℕ) : ℕ → ℕ
  | 0 => d
  | j+1 => max (stageCost p v d j) (amendCost p v d (stageCost p v d j))

def result (p v d : ℕ) := stageCost p v d (p+2)

lemma monotone_stage (p v d : ℕ) : Monotone (stageCost p v d) :=
  monotone_nat_of_le_succ (fun i => by rw [stageCost];exact le_max_left _ _)

include e

theorem stage (a : S.limited h Y.row M (p+1) v) (r : ℕ) :
    (joint S T).limited (ht h l) (b.stepRows Y r) M (p+1) (stageCost p v d r) := by
  induction r with
  | zero => exact e.initial h
  | succ r ih =>
    have u := e.amended a (b.admissible Y r).dec ih
    intro k i l' m
    rw [next,stageCost]
    split
    · exact promoted (le_max_right _ _) (u k i l' m)
    · exact promoted (le_max_left _ _) (ih k i l' m)

theorem final_rows (a : S.limited h Y.row M (p+1) v) :
    (joint S T).limited (ht h l) (b.matrix Y).row M (p+1) (result p v d) := by
  intro k i u m
  have t : (b.matrix Y).row i = b.stepRows Y (p+2) i :=
    (b.step_fixed Y (Nat.lt_succ_self _) (Nat.succ_le_succ u)).symm
  rw [t]
  exact e.stage a (p+2) k i u m

lemma seed_bound {u : Y.Filler} (a : S.quick Y u M p w) (t : n ≤ p)
    (z : (joint S T).item (ht h l) k n x) :
    (joint S T).batch (ht h l) M k (n+1) (1+w+1) (b.seed u n x) :=
  e.place_many (through (e.drop_one z) _ (a _ n t))

end Efficient
end Relative
end HaefligerThurston.Wall.Tuples
