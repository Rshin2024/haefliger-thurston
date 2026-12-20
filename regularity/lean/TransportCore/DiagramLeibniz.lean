import TransportCore.DiagramRing

/-! Graded Leibniz rule and the augmented differential ring. -/
noncomputable section
namespace FiniteOrderTools.Diagram
variable {X Y Z V : Type} {n m k : ℕ}

variable {G A : Type} [Monoid G] [Monoid A] {π : G →* A}

open FiniteOrderTools.Refinement FiniteOrderTools.Refinement.Tuples


lemma twist_pair_all (a : Normal X) (b : Normal Y) :
    twist _ (pair a b) = pair (twist _ a) (twist _ b) := by
  induction a using normal_induction with
  | zero => simp
  | add _ _ ih ik => simp only [map_add,AddMonoidHom.add_apply,ih,ik]
  | neg _ ih => simp only [map_neg,AddMonoidHom.neg_apply,ih]
  | init x xs =>
    induction b using normal_induction with
    | zero => simp
    | add _ _ ih ik => simp only [map_add,ih,ik]
    | neg _ ih => simp only [map_neg,ih]
    | init y ys => exact pair_twist (gen_degree x xs) (gen_degree y ys)

lemma multiplicative (x y : Chains π) : parity π (x*y) = parity π x * parity π y := by
  induction x using Diagram.induction with
  | zero => simp
  | add _ _ ih ik => simp only [add_mul,map_add,ih,ik]
  | neg _ ih => simp only [neg_mul,map_neg,ih]
  | init n F =>
    induction y using Diagram.induction with
    | zero => simp
    | add _ _ ih ik => simp only [mul_add,map_add,ih,ik]
    | neg _ ih => simp only [mul_neg,map_neg,ih]
    | init m H =>
      rw [times,parity_draw,parity_draw,parity_draw,times,twist_pair_all]

lemma Leibniz (x y : Chains π) : D π (x*y) = D π x*y + parity π x * D π y := by
  induction x using Diagram.induction with
  | zero => simp
  | add _ _ ih ik => simp only [add_mul,map_add,ih,ik];abel
  | neg _ ih => simp only [neg_mul,map_neg,ih];abel
  | init n F =>
    induction y using Diagram.induction with
    | zero => simp
    | add _ _ ih ik => simp only [mul_add,map_add,ih,ik];abel
    | neg _ ih => simp only [mul_neg,map_neg,ih];abel
    | init m H =>
      cases n with
      | zero => simp [show whole 0=[] from rfl]
      | succ n =>
        rw [times,d_draw,d_draw,parity_draw,d_draw,times,times,pair_leibniz (whole_grade n),
          twist_grade (whole_grade n),Wall.signed_first,map_add]

def signRing (π : G →* A) : Chains π →+* Chains π where
  toAddMonoidHom := parity π
  map_mul' := multiplicative
  map_one' := by
    change parity π (vertex π 1) = _
    rw [vertex,parity_draw,twist_simplex,List.length_nil,Refinement.sign_zero]
    rfl

def evaluate (π : G →* A) : Chains π →+* Normal G where
  toAddMonoidHom := P π
  map_mul' := projection_times
  map_one' := projection_point 1

end FiniteOrderTools.Diagram
