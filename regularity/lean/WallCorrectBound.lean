import WallEfficientMaps

/-! Polynomial cost of the kernel correction in the old-height filtration. -/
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


def residueCost (p t d : ℕ) := 0+(d+derive (p+1) t)+1

def repairCost (p t d r : ℕ) := r*(d+residueCost p t d+1)

include e

lemma residue_one (a : Decreases (ht h l) g)
    (c : (joint S T).limited (ht h l) g M (p+1) t) (le : n ≤ p)
    (u : (joint S T).item (ht h l) k n x) :
    (joint S T).batch (ht h l) M k n (residueCost p t d) (b.residue h g x) := by
  rw [residue_eq,run]
  exact Test.sub (start u M) (Test.differential a c (Nat.succ_le_succ le) (e.rise_one le u))

lemma correct_one (a : Decreases (ht h l) g)
    (c : (joint S T).limited (ht h l) g M (p+1) t) (le : n ≤ p)
    (u : (joint S T).item (ht h l) k n x) (r : ℕ) :
    (joint S T).batch (ht h l) M k (n+1) (repairCost p t d r) (b.correct h g r x) := by
  induction r generalizing k x with
  | zero =>
    rw [correct,AddMonoidHom.zero_apply]
    exact batch_zero ..
  | succ r ih =>
    rw [correct_succ,show repairCost p t d (r+1) =
      d+(residueCost p t d+repairCost p t d r)+1 by
        unfold repairCost;rw [Nat.succ_mul];omega]
    exact Test.sum (e.rise_one le u) (through (e.residue_one a c le u) _ (fun _ v => ih v))

theorem correct_bound (a : Decreases (ht h l) g)
    (c : (joint S T).limited (ht h l) g M (p+1) t) (le : n ≤ p)
    (u : (joint S T).batch (ht h l) M k n v x) (he : r ≤ p+1) :
    (joint S T).batch (ht h l) M k (n+1) (v+repairCost p t d (p+1))
      (b.correct h g r x) :=
  through u _ (fun _ z => promoted (Nat.mul_le_mul_right _ he) (e.correct_one a c le z r))

end Efficient
end Relative
end HaefligerThurston.Wall.Tuples
