import WallTestDecode

/-! The number of occurrences at a binary node is bounded by a fixed
multiple of one plus a linear combination of the two child costs. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples
open Finsupp HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples Tensor
variable {F G I J : Type} [Monoid F] [Monoid G] {h : I → ℕ} {l : J → ℕ}
    {n m p q d r k u v : ℕ} 

namespace Test
variable {S : Test I F} {T : Test J G} {x : Col I F} {y : Col J G}
    {X : Matrix (shape F) h} {Y : Matrix (shape G) l} 
    {s : Mark X} {t : Mark Y} {A : Contraction s} {B : Contraction t}

open SplitColumns

def nodePass (p d : ℕ) := passCost p d (verticalCost p) (p+1)

def jointRate (p d u v : ℕ) := nodePass p d + nodePass p d * cutCost p u v

theorem bounded_joint (f : S.bounded A p r u) (b : T.bounded B p r v)
    (a : S.rooted s) (dx : S.rows X (p+1) d) (dy : T.rows Y (p+1) d) :
    (S.joint T).bounded (contraction A B) p (2*(p+1)+r) (jointRate p d u v) := by
  intro k n e z w
  let E := sub_stable X Y
  have i := list_grade (Terms.single w)
  have done := stop_low _ _ _ E (low_mono (Nat.succ_le_succ e) (depth i))
  obtain ⟨c,g⟩ := pass_bound E (rises_joint S T p) (rows_joint dx dy) e (Terms.single w) (p+1)
  rw [one_mul] at c g
  change Terms _ _ (extendH A B z)
  rw [extendH,Retreat.carry_apply,Retreat.homotopy_eq _ done,Retreat.retract_eq _ done,
    ←add_assoc,jointRate]
  exact (raise (Nat.le_add_right _ r) g).add (on_many f b a e c)

def multiplier (p d : ℕ) := 1 + jointRate p d 1 1

lemma joint_growth (p d w : ℕ) (a : 1 ≤ w) :
    jointRate p d w w ≤ multiplier p d * w := by
  have s : splitCost p w w = splitCost p 1 1 * w := by
    rw [splitCost,splitCost,add_mul,one_mul,one_mul,mul_comm w]
  have c : cutCost p w w = cutCost p 1 1 * w := by
    rw [cutCost,s,cutCost,mul_assoc]
  rw [multiplier,jointRate,jointRate,c,add_mul,add_mul,one_mul,←mul_assoc]
  have g : nodePass p d ≤ nodePass p d * w := Nat.le_mul_of_pos_right _ a
  omega

end Test
end HaefligerThurston.Wall.Tuples
